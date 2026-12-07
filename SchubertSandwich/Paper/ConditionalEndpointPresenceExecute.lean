import SchubertSandwich.Paper.ConditionalEndpointPresenceProof
import SchubertSandwich.Paper.ConditionalEndpointProgramSpec

/-! # Running the padded scan on the selected indexed Renegar output -/

namespace Sandwich

open Complexity PolynomialSystems RelativizedClasses

variable {q k : ℕ} (elimination : TM q) (roots : TM k) (b : Polynomial ℕ)
  (geometry : ℕ) (allow : List Bool → ℕ) (rootConstant rootPower : ℕ) (A : Set ℕ)

local notation "endpointController" => OracleRecordProgram.withOracle
  (endpointProgram elimination roots b geometry allow rootConstant rootPower) A

private theorem presenceController_action (metadata : List Bool) (count cursor ordinal : ℕ)
    (found : Bool) :
    let frame := endpointPresenceFrame 0 count cursor ordinal metadata found
    (endpointController).action frame =
      endpointPresenceAction (endpointPresenceCall elimination b allow) endpointStartDegreeScan
        frame := by
  intro frame
  have tags := endpointPresenceFrame_tags 0 count cursor ordinal metadata found
  dsimp only [endpointPresenceFrame] at tags
  dsimp only [frame, endpointPresenceFrame]
  rw [endpointProgram_mainAction, endpointProgramAction, ite_eq_left tags.1, tags.2]
  rfl

private theorem presenceController_resume (metadata : List Bool) (count cursor ordinal : ℕ)
    (found reply : Bool) :
    let request := pair (endpointPresenceFrame 0 count cursor ordinal metadata found) [reply]
    (endpointController).resume request = endpointPresenceResume request := by
  intro request
  have tags := endpointPresenceFrame_tags 0 count cursor ordinal metadata found
  dsimp only [endpointPresenceFrame] at tags
  dsimp only [request, endpointPresenceFrame]
  rw [endpointProgram_mainResume, endpointProgramResume, pairFst_pair, ite_eq_left tags.1, tags.2]
  rfl

private theorem endpointPresenceTag_at {factor width cursor : ℕ} (output : RealQEOutput)
    (fits : cursor < factor * factor) :
    let read := fun j => (output.outputWord factor width)[j]?.getD false
    let row : Fin factor := ⟨cursor / factor, (Nat.div_lt_iff_lt_mul (by
      by_contra! h; simp [Nat.eq_zero_of_le_zero h] at fits)).2 fits⟩
    let col : Fin factor := ⟨cursor % factor, Nat.mod_lt _ (Nat.zero_lt_of_lt row.isLt)⟩
    (endpointPresenceTag factor width read cursor).isSome =
      read (endpointAtomPresenceAddress factor width row.val col.val) := by
  intro read row col
  unfold endpointPresenceTag
  rw [dite_eq_left fits]
  change (if read (endpointAtomPresenceAddress factor width row.val col.val) then some (row, col)
    else none).isSome = _
  cases read (endpointAtomPresenceAddress factor width row.val col.val) <;> simp

private theorem endpointPresenceTag_selected {factor width cursor : ℕ} (output : RealQEOutput)
    (fits : cursor < factor * factor) (c a : Fin factor)
    (found : endpointPresenceTag factor width (fun j => (output.outputWord factor width)[j]?.getD
      false) cursor = some (c, a)) :
    cursor = c.val * factor + a.val := by
  unfold endpointPresenceTag at found
  rw [dite_eq_left fits] at found
  dsimp only at found
  split_ifs at found
  · have h := Option.some.inj found
    have row : cursor / factor = c.val := congrArg (fun p => p.1.val) h
    have col : cursor % factor = a.val := congrArg (fun p => p.2.val) h
    rw [← row, ← col, Nat.div_add_mod']

/-- The boot scan stops at the chosen genuine polynomial and starts the degree scan there. -/
theorem endpointProgram_presence_evaluates (context rootFields : List Bool)
    (output : RealQEOutput) (factor width budget : ℕ) (bound : RenegarOutputBounds output factor
      width)
    (ordinal : Fin output.flatten.length) (answer : Bool) :
    let metadata := pair context (pair factor.bits (pair width.bits rootFields))
    let eval := RecordEvaluatesWithin (controller := (endpointController).controller) id budget
    let call := fun i : ℕ => endpointQEPhase elimination b allow (pair context i.bits)
    (∀ i : Fin (output.outputWord factor width).length,
      (endpointController).controller.index (call i.val) = recordPhaseRank 4 0 1 ∧
        eval (call i.val) ((output.outputWord factor width).get i)) →
    (∀ cursor ≤ factor * factor, ∀ skip ≤ ordinal.val, ∀ seen,
      (endpointPresenceFrame 0 (factor * factor) cursor skip metadata seen).length ≤ budget) →
    (∀ c a : Fin factor,
      output[c.val]?.bind (fun row => row[a.val]?) = some (output.flatten.get ordinal) →
      let coefficient := pair context (pair factor.bits (pair width.bits (c.val * factor +
        a.val).bits))
      eval (degreeScanFrame 0 factor ((width + 1) * factor) 0
        (pair coefficient rootFields) false) answer) →
    eval (endpointPresenceFrame 0 (factor * factor) 0 ordinal.val metadata false) answer := by
  intro metadata eval call reads charge degree
  let bits := output.outputWord factor width
  let atBit := fun i : ℕ => bits[i]?.getD false
  let tag := endpointPresenceTag factor width atBit
  obtain ⟨c, a, loc, atom⟩ := endpointOutputLocation_read output bound ordinal
  have found : selectPresentSlot tag (factor * factor) 0 ordinal.val = some (c, a) := by
    change selectPresentSlot (endpointPresenceTag factor width atBit) _ _ _ = _
    rw [endpointPresenceScan_eq]
    exact loc
  apply endpointPresenceScan_evaluates endpointController (endpointPresenceCall elimination b allow)
    endpointStartDegreeScan tag metadata (factor * factor) ordinal.val budget (c, a) answer found
    (endpointProgram_index elimination roots b geometry allow rootConstant rootPower A)
    (fun i j seen => presenceController_action elimination roots b geometry allow rootConstant
      rootPower A
      metadata (factor * factor) i j seen)
    (fun i j seen bit => presenceController_resume elimination roots b geometry allow rootConstant
      rootPower A
      metadata (factor * factor) i j seen bit) charge
  · intro cursor inside
    have positive : 0 < factor := Nat.zero_lt_of_lt a.isLt
    let row : Fin factor := ⟨cursor / factor, (Nat.div_lt_iff_lt_mul positive).2 inside⟩
    let col : Fin factor := ⟨cursor % factor, Nat.mod_lt _ positive⟩
    let address := endpointAtomPresenceAddress factor width row.val col.val
    have presence := endpointAtomPresenceAddress_read output row col (width := width)
    obtain ⟨fit, _⟩ := List.getElem?_eq_some_iff.mp presence
    have earlier := reads ⟨address, fit⟩
    have same : endpointPresenceCall elimination b allow (pair metadata cursor.bits) =
        call address := by
      exact endpointPresenceCall_spec elimination b allow context rootFields factor width cursor
    rw [same]
    refine ⟨earlier.1.trans_lt (by decide), ?_⟩
    have value : (tag cursor).isSome = bits.get ⟨address, fit⟩ := by
      change (endpointPresenceTag factor width atBit cursor).isSome = _
      rw [endpointPresenceTag_at output inside]
      change bits[address]?.getD false = _
      rw [List.getElem?_eq_getElem fit, Option.getD_some]
      rfl
    exact value.symm ▸ earlier.2
  · intro cursor inside selected
    have e := endpointPresenceTag_selected output inside c a selected
    rw [e]
    let coefficient := pair context (pair factor.bits (pair width.bits (c.val * factor +
      a.val).bits))
    let frame := degreeScanFrame 0 factor ((width + 1) * factor) 0
      (pair coefficient rootFields) false
    have initial : endpointStartDegreeScan (pair metadata (c.val * factor + a.val).bits) = frame
      := by
      exact endpointStartDegreeScan_spec context rootFields factor width (c.val * factor + a.val)
    rw [initial]
    exact ⟨phasedRecordIndex_spec true true 0 _, degree c a atom⟩

end Sandwich
