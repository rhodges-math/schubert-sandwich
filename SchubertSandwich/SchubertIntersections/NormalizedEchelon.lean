import SchubertSandwich.SchubertIntersections.BorelBigCell
import SchubertSandwich.SchubertIntersections.ForMathlib.UpperElimination

/-!
# Normalized echelon representatives of upper-triangular orbits

The pivot normalization determines the inversion-coordinate matrix once its
columns vanish above their pivot rows. For an upper-triangular orbit,
descending elimination proves precisely those additional zero entries.

## Main results

* `eq_cellMatrix_of_normalized` recovers a normalized matrix from its inversion entries.
* `upper_orbit_normalized_zero` proves the required zero entries by triangular elimination.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert
open scoped Matrix

universe u

/-- A normalized echelon matrix with zeros beyond its pivots is its inversion-coordinate matrix. -/
theorem eq_cellMatrix_of_normalized {R : Type u} [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) R)
    (hdiag : ∀ c, M (w c) c = 1)
    (hprev : ∀ r c, r < c → M (w r) c = 0)
    (habove : ∀ c r, w c < r → M r c = 0) :
    M = cellMatrix w (fun p => M (w p.val.2) p.val.1) := by
  ext r c
  simp only [cellMatrix, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, id_eq, cellLower]
  split_ifs with heq hinv
  · have hr : r = w c := by
      calc
        r = w (w.symm r) := (w.apply_symm_apply r).symm
        _ = w c := congrArg w heq
    rw [hr]
    exact hdiag c
  · simp only [Equiv.apply_symm_apply]
  · by_cases hrc : w.symm r < c
    · simpa only [Equiv.apply_symm_apply] using hprev (w.symm r) c hrc
    · have hcr : c < w.symm r := lt_of_le_of_ne (not_lt.mp hrc) (Ne.symm heq)
      have hn : ¬ r < w c := by
        intro hr
        apply hinv
        apply (FinPermutation.mem_inversionSet_iff w _ _).mpr
        exact ⟨hcr, by simpa only [Equiv.apply_symm_apply] using hr⟩
      have hrne : w c ≠ r := by
        intro hr
        apply heq
        rw [← hr, Equiv.symm_apply_apply]
      exact habove c r (lt_of_le_of_ne (not_lt.mp hn) hrne)

/-- Pivot-normalized columns in an upper-triangular orbit vanish beyond their pivot rows. -/
theorem upper_orbit_normalized_zero {K : Type u} [CommRing K] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (b C M : Matrix (Fin n) (Fin n) K)
    (hb : b.IsUpperTriangular) (hbdet : IsUnit b.det) (hC : C.IsUpperTriangular)
    (hfactor : M = b * (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) K) * C)
    (hprev : ∀ r c, r < c → M (w r) c = 0) :
    ∀ c r, w c < r → M r c = 0 := by
  let A := b⁻¹
  let : Invertible b := b.invertibleOfIsUnitDet hbdet
  have hA : A.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hb
  have hAdiag : ∀ i, IsUnit (A i i) := by
    intro i
    exact isUnit_diag_upper hA (Matrix.isUnit_nonsing_inv_det b hbdet) i
  have hAM : A * M = (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) K) * C := by
    rw [hfactor]
    simp only [A, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul b hbdet, Matrix.one_mul]
  intro c
  apply Matrix.eq_zero_above_of_upper_mulVec_of_isUnit A hA hAdiag (M.col c) (w c)
  intro r hr
  by_cases hrc : w.symm r < c
  · left
    simpa only [Matrix.col_apply, Equiv.apply_symm_apply] using hprev (w.symm r) c hrc
  · right
    have hne : w.symm r ≠ c := by
      intro heq
      apply hr.ne'
      calc
        r = w (w.symm r) := (w.apply_symm_apply r).symm
        _ = w c := congrArg w heq
    have hcr : c < w.symm r := lt_of_le_of_ne (not_lt.mp hrc) hne.symm
    rw [← Matrix.mulVec_single_one M c, Matrix.mulVec_mulVec, hAM,
      Matrix.mulVec_single_one, PEquiv.toMatrix_toPEquiv_mul]
    exact hC hcr

end SchubertIntersections
