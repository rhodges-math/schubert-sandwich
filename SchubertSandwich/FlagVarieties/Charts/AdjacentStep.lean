import SchubertSandwich.FlagVarieties.Charts.BigCellPoints
import SchubertSandwich.FlagVarieties.TypeA.Permutations.AdjacentSwaps
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Flag steps unchanged by an adjacent block

An invertible matrix supported on one adjacent block preserves every initial
coordinate subspace except the one cutting that block into two single columns.
-/

noncomputable section

namespace FlagVarieties

open Schubert.FinPermutation

variable {K : Type*} [Field K] {n : ℕ}

/-- An invertible adjacent block preserves every coordinate prefix not cutting its two columns. -/
theorem map_stdSpan_adjacent_eq (R : Matrix (Fin n) (Fin n) K) (hR : IsUnit R)
    (a : AdjacentPosition n) (j : Fin (n + 1)) (hj : j.val ≠ a.left.val + 1)
    (hsupport : ∀ i k, R i k ≠ 0 → i = k ∨
      ((i = a.left ∨ i = a.right) ∧ (k = a.left ∨ k = a.right))) :
    (stdSpan K n j.val).map (Matrix.toLin' R) = stdSpan K n j.val := by
  have hzero (i k : Fin n) (hi : j.val ≤ i.val) (hk : k.val < j.val) : R i k = 0 := by
    by_contra hnonzero
    rcases hsupport i k hnonzero with rfl | ⟨hrow, hcol⟩
    · omega
    · have hright := a.right_val
      rcases hrow with rfl | rfl <;> rcases hcol with rfl | rfl <;> omega
  have hle : (stdSpan K n j.val).map (Matrix.toLin' R) ≤ stdSpan K n j.val := by
    rw [stdSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    change (Matrix.toLin' R) ((Pi.basisFun K (Fin n)) k) ∈ stdSpan K n j.val
    rw [mem_stdSpan_iff]
    intro i hi
    simpa only [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one,
      Matrix.col_apply] using hzero i k hi hk
  apply Submodule.eq_of_le_of_finrank_eq hle
  exact (R.toLinearEquiv' hR.invertible).finrank_map_eq _

/-- Appending an adjacent invertible block changes only its middle flag step. -/
theorem matrixFlag_mul_adjacent_step (M R : Matrix (Fin n) (Fin n) K)
    (hM : IsUnit M.det) (hR : IsUnit R.det) (a : AdjacentPosition n)
    (hsupport : ∀ i k, R i k ≠ 0 → i = k ∨
      ((i = a.left ∨ i = a.right) ∧ (k = a.left ∨ k = a.right)))
    (j : Fin (n + 1)) (hj : j.val ≠ a.left.val + 1) :
    ((matrixFlag (M * R) (by rw [Matrix.det_mul]; exact hM.mul hR)).step j).toSubmodule =
      ((matrixFlag M hM).step j).toSubmodule := by
  rw [matrixFlag_step, matrixFlag_step, Matrix.toLin'_mul, Submodule.map_comp,
    map_stdSpan_adjacent_eq R ((Matrix.isUnit_iff_isUnit_det _).mpr hR) a j hj hsupport]

end FlagVarieties
