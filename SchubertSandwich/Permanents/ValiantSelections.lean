import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Choosing one forced edge from each XOR pair

A port selection forces its declared target row to the unit row at the selected source. Applying
the constraints from last to first agrees with peeling the newest attachment from the matrix.
-/

namespace Permanents

open Finset

/-- Force the selected external edges, with the newest pair applied first. -/
def selectedBaseEntries (gadgets : ℕ) (A : ℕ → ℕ → ℤ) (source target : ℕ → ℕ → ℕ)
    (choice : Fin gadgets → Fin 2) : ℕ → ℕ → ℤ :=
  (List.finRange gadgets).foldr (fun k B =>
    Function.update B (target k.val (choice k).val)
      (fun column => if column = source k.val (choice k).val then 1 else 0)) A

/-- Appending one port selection first forces that last edge, then all preceding selected edges. -/
theorem selectedBaseEntries_snoc (gadgets : ℕ) (A : ℕ → ℕ → ℤ)
    (source target : ℕ → ℕ → ℕ) (choice : Fin gadgets → Fin 2) (port : Fin 2) :
    selectedBaseEntries (gadgets + 1) A source target (Fin.snoc choice port) =
      selectedBaseEntries gadgets
        (Function.update A (target gadgets port.val)
          (fun column => if column = source gadgets port.val then 1 else 0)) source target
            choice := by
  simp only [selectedBaseEntries, List.finRange_succ_last, List.foldr_append, List.foldr_cons,
    List.foldr_nil, List.foldr_map, Fin.val_last, Fin.snoc_last, Fin.snoc_castSucc,
    Fin.val_castSucc]

private theorem forceRows_other {α : Type*} (indices : List α)
    (rowOf sourceOf : α → ℕ) (A : ℕ → ℕ → ℤ) (row column : ℕ)
    (hfresh : ∀ k ∈ indices, row ≠ rowOf k) :
    (indices.foldr (fun k B => Function.update B (rowOf k)
      (fun j => if j = sourceOf k then 1 else 0)) A) row column = A row column := by
  induction indices with
  | nil => rfl
  | cons k rest ih =>
      simp only [List.foldr_cons, Function.update_of_ne (hfresh k (by simp))]
      exact ih (fun j hj => hfresh j (by simp [hj]))

private theorem forceRows_target {α : Type*} [DecidableEq α] (indices : List α)
    (rowOf sourceOf : α → ℕ) (A : ℕ → ℕ → ℤ) (k : α)
    (hmem : k ∈ indices) (hinjective : Function.Injective rowOf) (column : ℕ) :
    (indices.foldr (fun j B => Function.update B (rowOf j)
      (fun c => if c = sourceOf j then 1 else 0)) A) (rowOf k) column =
      if column = sourceOf k then 1 else 0 := by
  induction indices with
  | nil => simp at hmem
  | cons j rest ih =>
      by_cases heq : k = j
      · subst j
        simp
      · simp only [List.foldr_cons, Function.update_of_ne (hinjective.ne heq)]
        exact ih (by simpa [heq] using hmem)

/-- A row outside all selected targets retains every original entry. -/
theorem selectedBaseEntries_other (gadgets : ℕ) (A : ℕ → ℕ → ℤ)
    (source target : ℕ → ℕ → ℕ) (choice : Fin gadgets → Fin 2) (row column : ℕ)
    (hfresh : ∀ k, row ≠ target k.val (choice k).val) :
    selectedBaseEntries gadgets A source target choice row column = A row column :=
  forceRows_other _ _ _ _ row column (fun k _ => hfresh k)

/-- A selected target row becomes the corresponding unit row when selected targets are distinct. -/
theorem selectedBaseEntries_target (gadgets : ℕ) (A : ℕ → ℕ → ℤ)
    (source target : ℕ → ℕ → ℕ) (choice : Fin gadgets → Fin 2)
    (hinjective : Function.Injective (fun k : Fin gadgets => target k.val (choice k).val))
    (k : Fin gadgets) (column : ℕ) :
    selectedBaseEntries gadgets A source target choice (target k.val (choice k).val) column =
      if column = source k.val (choice k).val then 1 else 0 :=
  forceRows_target _ _ _ _ k (List.mem_finRange k) hinjective column

/-- Summing all selections separates the newest port from the preceding choices. -/
theorem sum_selectedBaseEntries (gadgets : ℕ) (A : ℕ → ℕ → ℤ)
    (source target : ℕ → ℕ → ℕ) (value : (ℕ → ℕ → ℤ) → ℤ) :
    (∑ choice : Fin (gadgets + 1) → Fin 2,
      value (selectedBaseEntries (gadgets + 1) A source target choice)) =
      ∑ port : Fin 2, ∑ choice : Fin gadgets → Fin 2,
        value (selectedBaseEntries gadgets
          (Function.update A (target gadgets port.val)
            (fun column => if column = source gadgets port.val then 1 else 0))
          source target choice) := by
  classical
  calc
    _ = ∑ pair : Fin 2 × (Fin gadgets → Fin 2),
        value (selectedBaseEntries (gadgets + 1) A source target (Fin.snoc pair.2 pair.1)) :=
      ((Fin.snocEquiv (fun _ : Fin (gadgets + 1) => Fin 2)).sum_comp
        (fun choice => value (selectedBaseEntries (gadgets + 1) A source target choice))).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [selectedBaseEntries_snoc]

end Permanents
