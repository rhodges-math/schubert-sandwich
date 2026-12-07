import SchubertSandwich.Permanents.ValiantSelections
import SchubertSandwich.Permanents.WeightedControlledCount
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Private vertices for marked edges

A marked edge is represented by a private vertex with a unit loop and one unmarked outgoing
edge. Forcing its incoming row selects the marked edge and removes the private loop.
-/

namespace Permanents

/-- The unselected subdivision matrix in natural coordinates, zero outside its square box. -/
def subdivisionEntry (vertices gadgets : ℕ) (A : ℕ → ℕ → ℤ)
    (target : ℕ → ℕ → ℕ) (row column : ℕ) : ℤ :=
  if row < vertices then
    if column < vertices then A row column else
      if column < vertices + 2 * gadgets then
        if row = target ((column - vertices) / 2) ((column - vertices) % 2) then 1 else 0
      else 0
  else if row < vertices + 2 * gadgets then
    if row = column then 1 else 0
  else 0

/-- Private loops and outgoing unit edges preserve any entry bound of at least one. -/
theorem subdivisionEntry_abs_le (vertices gadgets : ℕ) (A : ℕ → ℕ → ℤ)
    (target : ℕ → ℕ → ℕ) (bound : ℤ) (hbound : 1 ≤ bound)
    (hA : ∀ row column, |A row column| ≤ bound) (row column : ℕ) :
    |subdivisionEntry vertices gadgets A target row column| ≤ bound := by
  unfold subdivisionEntry
  repeat' split_ifs
  all_goals first | exact hA _ _ | (norm_num; omega)

/-- A private vertex is selected when its port is the selected port of its occurrence. -/
def subdivisionChoice (gadgets : ℕ) (choice : Fin gadgets → Fin 2)
    (edge : Fin (2 * gadgets)) : Bool :=
  decide ((choice ⟨edge.val / 2, by have := edge.isLt; omega⟩).val = edge.val % 2)

/-- Private target labels distinguish every occurrence and port. -/
theorem subdivisionTarget_injective (vertices gadgets : ℕ) :
    Function.Injective (fun pair : Fin gadgets × Fin 2 =>
      vertices + 2 * pair.1.val + pair.2.val) := by
  intro first second heq
  change vertices + 2 * first.1.val + first.2.val =
    vertices + 2 * second.1.val + second.2.val at heq
  apply Prod.ext
  · apply Fin.ext
    have := first.2.isLt
    have := second.2.isLt
    omega
  · apply Fin.ext
    have := first.2.isLt
    have := second.2.isLt
    omega

/-- Selecting subdivided edges gives the controlled-edge matrix with precisely those bits set. -/
theorem selected_subdivisionEntry (vertices gadgets : ℕ) (A : ℕ → ℕ → ℤ)
    (source target : ℕ → ℕ → ℕ) (choice : Fin gadgets → Fin 2)
    (hsource : ∀ k < gadgets, ∀ p < 2, source k p < vertices)
    (htarget : ∀ k < gadgets, ∀ p < 2, target k p < vertices) :
    (fun row column : Fin vertices ⊕ Fin (2 * gadgets) =>
      selectedBaseEntries gadgets (subdivisionEntry vertices gadgets A target)
        source (fun k p => vertices + 2 * k + p) choice
        (finSumFinEquiv row).val (finSumFinEquiv column).val) =
      controlledMatrix (fun row column : Fin vertices => A row.val column.val)
        (fun edge : Fin (2 * gadgets) =>
          ⟨source (edge.val / 2) (edge.val % 2),
            hsource _ (by have := edge.isLt; omega) _ (Nat.mod_lt _ (by omega))⟩)
        (fun edge : Fin (2 * gadgets) =>
          ⟨target (edge.val / 2) (edge.val % 2),
            htarget _ (by have := edge.isLt; omega) _ (Nat.mod_lt _ (by omega))⟩)
        (subdivisionChoice gadgets choice) := by
  have hinj : Function.Injective (fun k : Fin gadgets =>
      vertices + 2 * k.val + (choice k).val) := by
    intro first second heq
    exact congrArg Prod.fst
      (subdivisionTarget_injective vertices gadgets
        (a₁ := (first, choice first)) (a₂ := (second, choice second)) heq)
  funext row column
  cases row with
  | inl row =>
      have hrow : ∀ k : Fin gadgets, row.val ≠ vertices + 2 * k.val + (choice k).val :=
        fun _ => by have := row.isLt; omega
      cases column with
      | inl column =>
          rw [selectedBaseEntries_other _ _ _ _ _ _ _ hrow]
          simp [subdivisionEntry, controlledMatrix, Matrix.fromBlocks]
      | inr column =>
          rw [selectedBaseEntries_other _ _ _ _ _ _ _ hrow]
          simp [subdivisionEntry, controlledMatrix, Matrix.fromBlocks, Fin.ext_iff]
  | inr row =>
      let k : Fin gadgets := ⟨row.val / 2, by have := row.isLt; omega⟩
      have hrow : vertices + 2 * k.val + row.val % 2 = vertices + row.val := by
        dsimp only [k]
        omega
      by_cases hs : (choice k).val = row.val % 2
      · have hselected := selectedBaseEntries_target gadgets
          (subdivisionEntry vertices gadgets A target) source
          (fun k p => vertices + 2 * k + p) choice hinj k
        have hindex : vertices + 2 * k.val + (choice k).val = vertices + row.val := by
          rw [hs]
          exact hrow
        cases column with
        | inl column =>
            rw [show (finSumFinEquiv (.inr row)).val = vertices + row.val from rfl,
              ← hindex, hselected]
            simp [controlledMatrix, Matrix.fromBlocks, subdivisionChoice, k, hs, Fin.ext_iff]
        | inr column =>
            rw [show (finSumFinEquiv (.inr row)).val = vertices + row.val from rfl,
              ← hindex, hselected]
            have hsourceLt := hsource (row.val / 2) k.isLt (row.val % 2)
              (Nat.mod_lt _ (by omega))
            simp [controlledMatrix, Matrix.fromBlocks, Matrix.diagonal_apply,
              subdivisionChoice, k, hs, show vertices + column.val ≠
                source (row.val / 2) (row.val % 2) by omega]
      · have hfresh : ∀ j : Fin gadgets,
            vertices + row.val ≠ vertices + 2 * j.val + (choice j).val := by
          intro j heq
          have hj : j = k := by
            apply Fin.ext
            have := (choice j).isLt
            dsimp only [k]
            omega
          subst j
          have := (choice k).isLt
          omega
        cases column with
        | inl column =>
            rw [selectedBaseEntries_other _ _ _ _ _ _ _ hfresh]
            simp [subdivisionEntry, controlledMatrix, Matrix.fromBlocks, subdivisionChoice,
              k, hs, show ¬ vertices + row.val < vertices by omega,
              show vertices + row.val ≠ column.val by have := column.isLt; omega]
        | inr column =>
            rw [selectedBaseEntries_other _ _ _ _ _ _ _ hfresh]
            simp [subdivisionEntry, controlledMatrix, Matrix.fromBlocks, Matrix.diagonal_apply,
              subdivisionChoice, k, hs, Fin.ext_iff]

end Permanents
