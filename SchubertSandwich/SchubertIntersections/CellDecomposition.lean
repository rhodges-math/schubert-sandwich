import SchubertSandwich.SchubertIntersections.CellNormalForm
import SchubertSandwich.FlagVarieties.Charts.FieldCover
import SchubertSandwich.FlagVarieties.Foundations.TypeA.MatrixBruhatDecomposition

/-!
# Elementary cell decomposition of complete flags

Every field-valued flag has an invertible adapted matrix. Upper-triangular
matrix elimination supplies its Bruhat factorization, and the affine normal
form then supplies the inversion coordinates of its cell.

## Main results

* `exists_inBigCell` gives a permutation pivot chart for every field-valued flag.
* `exists_cellFlag_eq` places every flag in an affine cell parametrization.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties FlagVarieties.Foundations Schubert.Geometry

universe u

/-- Every complete coordinate flag over a field lies in a permutation pivot big cell. -/
theorem exists_inBigCell {K : Type u} [Field K] {n : ℕ} (P : CoordinateFlag K n) :
    ∃ w : Equiv.Perm (Fin n), InBigCell w P := by
  let F := RingFlag.toFieldFlag P
  have hdim (j : ℕ) (hj : j ≤ n) : Module.finrank K (F.stepNat j) = j := by
    rw [F.stepNat_of_le j hj]
    exact FieldFlags.step_finrank F _
  obtain ⟨w, hw⟩ := exists_perm_isCompl_tailSpan F.stepNat F.stepNat_mono hdim
  refine ⟨w, fun j => ?_⟩
  have h := hw j.val (Nat.le_of_lt_succ j.isLt)
  rw [CompleteFlag.stepNat_fin, RingFlag.toFieldFlag_step] at h
  exact h

/-- Every complete coordinate flag over a field is the flag of an invertible matrix. -/
theorem exists_matrixFlag_eq {K : Type u} [Field K] {n : ℕ} (P : CoordinateFlag K n) :
    ∃ (M : Matrix (Fin n) (Fin n) K) (hM : IsUnit M.det), matrixFlag M hM = P := by
  obtain ⟨w, hP⟩ := exists_inBigCell P
  exact ⟨bigCellMatrix hP, isUnit_det_bigCellMatrix hP, matrixFlag_bigCellMatrix hP⟩

/-- The carried pivot-matrix convention is the permutation frame used by the cell coordinates. -/
theorem pivotMatrix_eq_permMatrix {K : Type u} [Field K] {n : ℕ}
    (w : Equiv.Perm (Fin n)) :
    pivotMatrix (K := K) w =
      (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) K) := by
  rw [← Matrix.mul_one (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) K),
    PEquiv.toMatrix_toPEquiv_mul]
  ext r c
  simp [pivotMatrix, Matrix.submatrix_apply, Matrix.one_apply, Equiv.eq_symm_apply, eq_comm]

/-- Every complete coordinate flag lies in an affine inversion-coordinate cell. -/
theorem exists_cellFlag_eq {K : Type u} [Field K] {n : ℕ} (P : CoordinateFlag K n) :
    ∃ (w : Equiv.Perm (Fin n)) (x : CellIndex w → K), cellFlag w x = P := by
  obtain ⟨M, hM, hP⟩ := exists_matrixFlag_eq P
  obtain ⟨B, C, w, hB, hC, huB, huC, hfactor⟩ :=
    TypeA.exists_upper_perm_upper_of_det_ne_zero n M hM.ne_zero
  rw [pivotMatrix_eq_permMatrix] at hfactor
  have hBdet := (Matrix.isUnit_iff_isUnit_det B).mp huB
  have hCdet := (Matrix.isUnit_iff_isUnit_det C).mp huC
  have hBPdet : IsUnit (B *
      (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) K)).det := by
    rw [Matrix.det_mul, Matrix.det_permutation]
    exact hBdet.mul ((Equiv.Perm.sign w.symm).isUnit.map (Int.castRingHom K))
  have hdrop : matrixFlag M hM =
      matrixFlag (B * (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) K)) hBPdet :=
    (matrixFlag_congr' hfactor).trans
      (matrixFlag_mul_of_upper _ C hBPdet (hfactor ▸ hM) hCdet hC)
  obtain ⟨x, hx, _⟩ := exists_cellFlag_eq_matrixFlag_upper_perm w hB hBdet (hgb := hBPdet)
  exact ⟨w, x, hx.trans (hdrop.symm.trans hP)⟩

end SchubertIntersections
