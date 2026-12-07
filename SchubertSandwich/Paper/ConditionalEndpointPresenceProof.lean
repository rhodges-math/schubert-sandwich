import SchubertSandwich.Paper.ConditionalEndpointPresenceScan
import SchubertSandwich.Paper.ConditionalEndpointPresenceOrder
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BoundedRecordEvaluation
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordWordController

/-! # The saved cursor implements selection by unpadded ordinal -/

namespace Sandwich

open Complexity RelativizedClasses

/-- The scan advances one padded slot per iteration and terminates at the prescribed present
slot. The same rank is restored after each presence query. -/
theorem endpointPresenceScan_evaluates {α : Type*} (program : RecordWordProgram)
    (readSlot foundAt : List Bool → List Bool) (tag : ℕ → Option α)
    (metadata : List Bool) (count ordinal width : ℕ) (selected : α) (answer : Bool)
    (locate : selectPresentSlot tag count 0 ordinal = some selected) :
    let frame := fun cursor skip => endpointPresenceFrame 0 count cursor skip metadata
    let eval := RecordEvaluatesWithin (controller := program.controller) id width
    program.index = phasedRecordIndex →
    (∀ cursor skip seen, program.action (frame cursor skip seen) =
      endpointPresenceAction readSlot foundAt (frame cursor skip seen)) →
    (∀ cursor skip seen bit, let request := pair (frame cursor skip seen) [bit]
      program.resume request = endpointPresenceResume request) →
    (∀ cursor ≤ count, ∀ skip ≤ ordinal, ∀ seen, (frame cursor skip seen).length ≤ width) →
    (∀ cursor < count, let child := readSlot (pair metadata cursor.bits)
      program.controller.index child < recordPhaseRank 4 0 3 ∧ eval child (tag cursor).isSome) →
    (∀ cursor < count, tag cursor = some selected →
      let next := foundAt (pair metadata cursor.bits)
      program.controller.index next = recordPhaseRank 4 0 3 ∧ eval next answer) →
    eval (frame 0 ordinal false) answer := by
  intro frame eval index act resume charge read found
  have rank (cursor skip : ℕ) (seen : Bool) :
      program.controller.index (frame cursor skip seen) = recordPhaseRank 4 0 3 := by
    change Nat.fromBitsLE (program.index (frame cursor skip seen)) = _
    rw [index]
    exact phasedRecordIndex_spec true true _ _
  have loop : ∀ fuel cursor skip, cursor + fuel = count → skip ≤ ordinal →
      selectPresentSlot tag fuel cursor skip = some selected → eval (frame cursor skip false)
        answer := by
    intro fuel
    induction fuel with
    | zero =>
      intro cursor skip _ _ h
      cases h
    | succ fuel ih =>
      intro cursor skip hcursor hskip hfound
      have inside : cursor < count := by omega
      let saved := frame cursor skip false
      let child := readSlot (pair metadata cursor.bits)
      obtain ⟨earlier, runChild⟩ := read cursor inside
      have ask : program.controller.localAction saved = .request child saved := by
        change RecordAction.decode (program.action (frame cursor skip false)) = _
        rw [act, endpointPresenceAction_spec]
        simp [RecordAction.decode, inside, child, saved, frame]
      have returns (bit : Bool) : program.controller.resume saved bit =
          frame (if bit && decide (skip = 0) then cursor else cursor + 1)
            (if bit then skip - 1 else skip) (bit && decide (skip = 0)) := by
        change program.resume (pair (frame cursor skip false) [bit]) = _
        rw [resume, endpointPresenceResume_spec]
      have savedFits := charge cursor inside.le skip hskip false
      refine .request savedFits savedFits ask ((rank cursor skip false).symm ▸ earlier)
        rfl ?_ runChild ?_
      · change program.controller.index (program.controller.resume saved (tag cursor).isSome) =
          program.controller.index (frame cursor skip false)
        rw [returns, rank, rank]
      · change eval (program.controller.resume saved (tag cursor).isSome) answer
        rw [returns]
        cases h : tag cursor with
        | none =>
          simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false]
          exact ih (cursor + 1) skip (by omega) hskip (by simpa [selectPresentSlot, h] using hfound)
        | some item =>
          cases skip with
          | zero =>
            have eq : item = selected := by
              simpa only [selectPresentSlot, h, Option.some.injEq] using hfound
            have hit := found cursor inside (eq ▸ h)
            have close : program.controller.localAction (frame cursor 0 true) =
                .next (foundAt (pair metadata cursor.bits)) := by
              change RecordAction.decode (program.action (frame cursor 0 true)) = _
              rw [act, endpointPresenceAction_spec]
              rfl
            simp only [Option.isSome_some, decide_true, Bool.true_and, ite_true, Nat.zero_sub]
            exact .next (charge cursor inside.le 0 (Nat.zero_le _) true) close
              (hit.1.trans (rank _ _ _).symm) hit.2
          | succ skip =>
            simp only [Option.isSome_some, Nat.succ_ne_zero, decide_false, Bool.true_and,
              Bool.false_eq_true, ite_false, ite_true, Nat.add_sub_cancel]
            exact ih (cursor + 1) skip (by omega) (by omega)
              (by simpa only [selectPresentSlot, h] using hfound)
  exact loop count 0 ordinal (Nat.zero_add _) le_rfl locate

end Sandwich
