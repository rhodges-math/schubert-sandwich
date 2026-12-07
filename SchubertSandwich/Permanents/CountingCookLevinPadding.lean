import SchubertSandwich.Permanents.CountingCookLevinSlots
import Complexitylib.SAT.Semantics
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Canonical padding of finite tableau assignments

Every variable in the mixed-radix box has one fixed position. Negative unit clauses set every
unused slot and every choice slot to false, so deterministic traces have no padding multiplicity.
-/

namespace Permanents

open Complexity.SAT

/-- State, cell and head slots used by a deterministic tableau; choice slots are fixed false. -/
def cookLevinActiveSlot (states steps positions : ℕ)
    (slot : CookLevinSlot states steps positions) : Prop :=
  (slot.1.1.1.1.val = 0 ∧ slot.1.1.2.val < states ∧ slot.1.2.val = 0 ∧ slot.2.val = 0) ∨
  (slot.1.1.1.1.val = 2 ∧ slot.1.1.2.val < 3 ∧ slot.1.2.val ≤ positions) ∨
  (slot.1.1.1.1.val = 3 ∧ slot.1.1.2.val < 3 ∧ slot.1.2.val ≤ positions ∧ slot.2.val = 0)

/-- Whether a finite slot is active is decided by its bounded coordinate tests. -/
instance (states steps positions : ℕ) (slot : CookLevinSlot states steps positions) :
    Decidable (cookLevinActiveSlot states steps positions slot) :=
  by unfold cookLevinActiveSlot; infer_instance

/-- One negative unit for every unused variable in the full finite box. -/
def cookLevinPaddingCNF (states steps positions : ℕ) : CNF :=
  (List.finRange (cookLevinVariableCount states steps positions)).flatMap fun index =>
    if cookLevinActiveSlot states steps positions
      ((cookLevinSlotEquiv states steps positions).symm index) then []
    else [[⟨false, index.val⟩]]

/-- The padding clauses force exactly the nonactive indexed positions to false. -/
theorem cookLevinPadding_eval_index (states steps positions : ℕ) (assignment : Assignment) :
    CNF.eval assignment (cookLevinPaddingCNF states steps positions) = true ↔
      ∀ index : Fin (cookLevinVariableCount states steps positions),
        ¬cookLevinActiveSlot states steps positions
          ((cookLevinSlotEquiv states steps positions).symm index) →
            assignment.get index.val = false := by
  simp [cookLevinPaddingCNF, CNF.eval, List.all_flatMap, List.all_eq_true,
    Clause.eval, Lit.eval]

/-- Coordinate slots give the same exact canonical padding constraints. -/
theorem cookLevinPadding_eval (states steps positions : ℕ) (assignment : Assignment) :
    CNF.eval assignment (cookLevinPaddingCNF states steps positions) = true ↔
      ∀ slot : CookLevinSlot states steps positions,
        ¬cookLevinActiveSlot states steps positions slot →
          assignment.get (cookLevinSlotEquiv states steps positions slot).val = false := by
  rw [cookLevinPadding_eval_index]
  constructor
  · intro h slot hunused
    exact h _ (by simpa only [Equiv.symm_apply_apply] using hunused)
  · intro h index hunused
    simpa only [Equiv.apply_symm_apply] using
      h ((cookLevinSlotEquiv states steps positions).symm index) hunused

/-- Satisfying assignments have exactly the declared finite variable domain. -/
abbrev FiniteSatisfyingAssignment (width : ℕ) (formula : CNF) :=
  {bits : Fin width → Bool // CNF.eval (List.ofFn bits) formula = true}

/-- The finite-domain satisfying-assignment count, with no extra out-of-range free bits. -/
def countCNF (width : ℕ) (formula : CNF) : ℕ :=
  Fintype.card (FiniteSatisfyingAssignment width formula)

/-- There are at most two to the declared variable count satisfying assignments. -/
theorem countCNF_le (width : ℕ) (formula : CNF) : countCNF width formula ≤ 2 ^ width := by
  unfold countCNF
  calc
    Fintype.card (FiniteSatisfyingAssignment width formula) ≤
        Fintype.card (Fin width → Bool) := Fintype.card_subtype_le _
    _ = 2 ^ width := by simp

end Permanents
