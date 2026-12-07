import SchubertSandwich.Permanents.CountingCookLevinPadding
import SchubertSandwich.Permanents.CountingCookLevinFlat
import SchubertSandwich.Permanents.CountingCookLevinRename

/-!
# The deterministic choice bits of canonical tableaux

Every choice variable lies in the full finite box and is inactive. Its negative unit therefore
forces false, and exact renaming carries this constraint to the original tableau's choice stream.
-/

namespace Permanents

open Complexity
open Complexity.SAT
open Complexity.SAT.Tableau

/-- Every in-range flat choice variable is false under the explicit padding clauses. -/
theorem cookLevinPadding_choice_false (states steps positions : ℕ) (assignment : Assignment)
    (hpadding : CNF.eval assignment (cookLevinPaddingCNF states steps positions) = true)
    {time : ℕ} (htime : time ≤ steps) :
    assignment.get (vChoiceF states steps positions time) = false := by
  let slot : CookLevinSlot states steps positions :=
    ((((⟨1, by decide⟩, ⟨time, Nat.lt_succ_of_le htime⟩),
      ⟨0, lt_of_lt_of_le (by decide : 0 < 3) (le_max_right states 3)⟩),
      ⟨0, by omega⟩), ⟨0, by decide⟩)
  have hunused : ¬cookLevinActiveSlot states steps positions slot := by
    simp [cookLevinActiveSlot, slot]
  have hread := (cookLevinPadding_eval states steps positions assignment).mp hpadding slot hunused
  simpa only [cookLevinSlotEquiv_flat, slot, vChoiceF] using hread

/-- The assignment lifted to original tableau indices has the unique all-false choice stream. -/
theorem cookLevinPadding_push_choice_false (N : NTM 1) (steps positions : ℕ)
    (assignment : Assignment)
    (hpadding : CNF.eval assignment
      (cookLevinPaddingCNF (Fintype.card N.Q) steps positions) = true)
    {time : ℕ} (htime : time ≤ steps) :
    (pushAssignment (encOf N steps positions) assignment).get (vChoice time) = false := by
  have hread := pushAssignment_get (encOf_injective N steps positions) assignment
    (vChoiceF (Fintype.card N.Q) steps positions time)
  rw [encOf, flatToEnc_vChoiceF (Fintype.card N.Q) steps positions htime] at hread
  exact hread.trans (cookLevinPadding_choice_false _ _ _ assignment hpadding htime)

/-- A finite assignment reads its indexed bit exactly, without an extra tail convention. -/
theorem finiteAssignment_get {width : ℕ} (bits : Fin width → Bool) (index : Fin width) :
    Assignment.get (List.ofFn bits) index.val = bits index := by
  simp [Assignment.get]

end Permanents
