import SchubertSandwich.Permanents.ExactlyOnePairs
import SchubertSandwich.Encodings.FiniteCodeOrder

/-! # Increasing addresses for the unused variables

The unused-variable subtype is numbered in its inherited variable order. Its address is the
number of unused variables preceding it, matching the bounded natural scan.
-/

noncomputable section

namespace Permanents.ClauseSystem

open scoped Classical

variable {variableCount clauseCount occurrenceCount : ℕ}

private def unusedSet (system : ClauseSystem variableCount clauseCount occurrenceCount) :
    Finset (Fin variableCount) := Finset.univ.filter (fun var => fibreCount system.var var = 0)

private theorem unusedSet_card (system : ClauseSystem variableCount clauseCount occurrenceCount) :
    (unusedSet system).card = Nat.card system.UnusedVariable := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

private def unusedSetEquiv (system : ClauseSystem variableCount clauseCount occurrenceCount) :
    system.UnusedVariable ≃ ↥(unusedSet system) :=
  Equiv.subtypeEquivRight (fun _ => by simp only [unusedSet, Finset.mem_filter,
    Finset.mem_univ, true_and])

/-- Number unused variables in their increasing original variable order. -/
def unusedVariableNumbering (system : ClauseSystem variableCount clauseCount occurrenceCount) :
    system.UnusedVariable ≃ Fin (Nat.card system.UnusedVariable) :=
  (unusedSetEquiv system).trans
    ((unusedSet system).orderIsoOfFin (unusedSet_card system)).symm.toEquiv

/-- Comparing unused-variable addresses is the same as comparing their original variables. -/
theorem unusedVariableNumbering_lt_iff
    (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (left right : system.UnusedVariable) :
    system.unusedVariableNumbering left < system.unusedVariableNumbering right ↔
      left.val < right.val :=
  ((unusedSet system).orderIsoOfFin (unusedSet_card system)).symm.lt_iff_lt

/-- An unused-variable address counts exactly the preceding unused variables. -/
theorem unusedVariableNumbering_val
    (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (var : system.UnusedVariable) :
    (system.unusedVariableNumbering var).val =
      ((Finset.univ : Finset (Fin variableCount)).filter
        (fun other => other < var.val ∧ fibreCount system.var other = 0)).card := by
  have hmono : StrictMono (fun i : Fin (Nat.card system.UnusedVariable) =>
      ((system.unusedVariableNumbering).symm i).val.val) := by
    intro i j hij
    have h := (unusedVariableNumbering_lt_iff system
      ((system.unusedVariableNumbering).symm i) ((system.unusedVariableNumbering).symm j)).mp
      (by simpa only [Equiv.apply_symm_apply] using hij)
    exact h
  have hprefix := Encodings.finiteCode_prefixCard (system.unusedVariableNumbering).symm
    (fun other : system.UnusedVariable => other.val.val) hmono
    (system.unusedVariableNumbering var)
  simp only [Equiv.symm_apply_apply] at hprefix
  let e : {other : system.UnusedVariable // other.val.val < var.val.val} ≃
      {other : Fin variableCount // other < var.val ∧ fibreCount system.var other = 0} :=
    { toFun := fun other => ⟨other.val.val, other.property, other.val.property⟩
      invFun := fun other => ⟨⟨other.val, other.property.2⟩, other.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← hprefix, Fintype.card_congr e, Fintype.card_subtype]

end Permanents.ClauseSystem
