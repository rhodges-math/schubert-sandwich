import SchubertSandwich.Permanents.SignedPermanentExpansion
import SchubertSandwich.Permanents.SignedPermanentReindex
import Mathlib.Data.Fin.SuccPred

/-!
# Ordered cofactor expansion for permanents

Removing a selected column in increasing order gives the usual first-row expansion. Composing
two deletions enumerates exactly the complement of the two removed columns, in either order.
-/

namespace Permanents

open Finset

/-- A swap followed by successor enumerates exactly the complement of the swapped pivot. -/
theorem swap_succ_range {n : ℕ} (pivot : Fin (n + 1)) :
    Set.range (fun i : Fin n => Equiv.swap 0 pivot i.succ) =
      Set.range pivot.succAbove := by
  rw [Fin.range_succAbove]
  ext value
  simp only [Set.mem_range, Equiv.swap_apply_eq_iff, Fin.exists_succ_eq,
    Set.mem_compl_iff, Set.mem_singleton_iff, ne_eq, Equiv.swap_apply_left]

/-- Expanding the first row removes the selected column in increasing order. -/
theorem permanent_expand_firstRow {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix.permanent A = ∑ p : Fin (n + 1), A 0 p *
      Matrix.permanent (A.submatrix Fin.succ p.succAbove) := by
  rw [← Matrix.permanent_transpose A, permanent_expand_zero]
  apply Finset.sum_congr rfl
  intro pivot _
  congr 1
  rw [← Matrix.permanent_transpose]
  exact permanent_cols_same_range (fun i j => A i.succ j)
    (fun i => Equiv.swap 0 pivot i.succ) pivot.succAbove
    (by intro i j h; exact Fin.succ_injective n ((Equiv.swap 0 pivot).injective h))
    Fin.succAbove_right_injective (swap_succ_range pivot)

/-- Two successive column deletions enumerate precisely the complement of their two pivots. -/
theorem succAbove_comp_range {n : ℕ} (first : Fin (n + 2)) (second : Fin (n + 1)) :
    Set.range (fun i : Fin n => first.succAbove (second.succAbove i)) =
      {value | value ≠ first ∧ value ≠ first.succAbove second} := by
  ext value
  constructor
  · rintro ⟨index, rfl⟩
    exact ⟨Fin.succAbove_ne _ _, fun h =>
      Fin.succAbove_ne second index (Fin.succAbove_right_injective h)⟩
  · rintro ⟨hfirst, hsecond⟩
    obtain ⟨middle, hmiddle⟩ := Fin.exists_succAbove_eq hfirst
    have hne : middle ≠ second := by
      intro h
      exact hsecond (hmiddle.symm.trans (congrArg first.succAbove h))
    obtain ⟨index, hindex⟩ := Fin.exists_succAbove_eq hne
    exact ⟨index, (congrArg first.succAbove hindex).trans hmiddle⟩

/-- Adding an initial block of indices commutes with deleting a pivot in the later block. -/
theorem succAbove_natAdd {n m : ℕ} (pivot : Fin (m + 1)) (index : Fin m) :
    (Fin.natAdd n pivot).succAbove (Fin.natAdd n index) =
      Fin.natAdd n (pivot.succAbove index) := by
  unfold Fin.succAbove
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_natAdd, Nat.add_lt_add_iff_left]
  split <;> rfl

/-- Deleting a pivot in the last block leaves every earlier column in place. -/
theorem succAbove_natAdd_castAdd {n m : ℕ} (pivot : Fin (m + 1)) (index : Fin n) :
    (Fin.natAdd n pivot).succAbove (Fin.castAdd m index) = Fin.castAdd (m + 1) index := by
  rw [Fin.succAbove_of_castSucc_lt]
  · rfl
  · change index.val < n + pivot.val
    omega

/-- If the first row vanishes on an initial block, only the final columns enter its expansion. -/
theorem permanent_expand_lastColumns {R : Type*} [CommSemiring R] {n k : ℕ}
    (A : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) R)
    (hzero : ∀ i : Fin n, A 0 (Fin.castAdd (k + 1) i) = 0) :
    Matrix.permanent A = ∑ p : Fin (k + 1), A 0 (Fin.natAdd n p) *
      Matrix.permanent (A.submatrix Fin.succ (Fin.natAdd n p).succAbove) := by
  let term : Fin (n + (k + 1)) → R := fun p => A 0 p *
    Matrix.permanent (A.submatrix Fin.succ p.succAbove)
  have hsum : ∑ i : Fin n, term (Fin.castAdd (k + 1) i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact (congrArg (fun value => value * Matrix.permanent
      (A.submatrix Fin.succ (Fin.castAdd (k + 1) i).succAbove)) (hzero i)).trans (zero_mul _)
  calc
    Matrix.permanent A = ∑ p, term p := permanent_expand_firstRow A
    _ = (∑ i : Fin n, term (Fin.castAdd (k + 1) i)) +
        ∑ p : Fin (k + 1), term (Fin.natAdd n p) := Fin.sum_univ_add term
    _ = _ := by rw [hsum, zero_add]

end Permanents
