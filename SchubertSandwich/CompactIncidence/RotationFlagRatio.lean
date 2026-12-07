import SchubertSandwich.CompactIncidence.DiskRatio
import SchubertSandwich.CompactIncidence.BruhatFactorization
import SchubertSandwich.SchubertIntersections.CellFrames

/-! # The affine line of the last rotated column

Equality of the represented flags makes the relative frame upper triangular.
Its active lower-left entry gives equality of the first-column ratios. The
strict radial monotonicity then recovers the disk coordinate.
-/

noncomputable section

namespace CompactIncidence

open FlagVarieties SchubertIntersections Schubert.FinPermutation RationalRotations

/-- The first diagonal entry of a disk rotation is nonzero in the open disk. -/
theorem rotationBlock_upper_ne_zero {z : ℂ} (hz : ‖z‖ < 1) :
    rotationBlock z 0 0 ≠ 0 := by
  change (((1 - Complex.normSq z) / rotationDenom z : ℝ) : ℂ) ≠ 0
  apply Complex.ofReal_ne_zero.mpr
  apply div_ne_zero _ (rotationDenom_pos z).ne'
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg z]

/-- The lower-left entry of the relative rotation is the cross-product of its two column ratios. -/
theorem rotationBlock_relative_lower (z t : ℂ) :
    (star (rotationBlock z) * rotationBlock t) 1 0 =
      rotationBlock z 0 0 * rotationBlock t 1 0 -
        rotationBlock z 1 0 * rotationBlock t 0 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, rotationBlock, map_ofNat]
  ring

/-- Equal adjacent-rotation flags have the same affine first-column ratio. -/
theorem diskRotationFlag_ratio {n : ℕ} (a : Fin (n - 1)) {z t : ℂ}
    (hz : ‖z‖ < 1) (ht : ‖t‖ < 1)
    (heq : matrixFlag (diskRotationUnit a z).val
        ((Matrix.isUnit_iff_isUnit_det _).mp (diskRotationUnit a z).isUnit) =
      matrixFlag (diskRotationUnit a t).val
        ((Matrix.isUnit_iff_isUnit_det _).mp (diskRotationUnit a t).isUnit)) :
    diskColumnRatio z = diskColumnRatio t := by
  have hupper := (matrixFlag_eq_iff _ _ _ _).mp heq
  have hzero := hupper (adjacentPositionOfIndex a).left_lt_right
  have hinv : ((diskRotationUnit a z)⁻¹).val = star (diskRotation a z) := rfl
  rw [← Matrix.GeneralLinearGroup.coe_inv, hinv] at hzero
  change (star (blockEmbed (adjacentEmbedding a) (rotationBlock z)) *
      blockEmbed (adjacentEmbedding a) (rotationBlock t))
        (adjacentPositionOfIndex a).right (adjacentPositionOfIndex a).left = 0 at hzero
  rw [← blockEmbed_star, ← blockEmbed_mul] at hzero
  have hlocal : (star (rotationBlock z) * rotationBlock t) 1 0 = 0 := by
    exact (blockEmbed_apply (adjacentEmbedding a)
      (star (rotationBlock z) * rotationBlock t) 1 0).symm.trans hzero
  rw [rotationBlock_relative_lower, sub_eq_zero] at hlocal
  apply (div_eq_div_iff (rotationBlock_upper_ne_zero hz) (rotationBlock_upper_ne_zero ht)).mpr
  simpa only [mul_comm] using hlocal.symm

/-- Fixing a preceding frame, the final flag determines the nonzero open-disk coordinate. -/
theorem lastRotationFlag_injective {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (a : Fin (n - 1)) {z t : ℂ} (hz : z ≠ 0 ∧ ‖z‖ < 1) (ht : t ≠ 0 ∧ ‖t‖ < 1)
    (heq : matrixFlag (g * diskRotationUnit a z).val
        ((Matrix.isUnit_iff_isUnit_det _).mp (g * diskRotationUnit a z).isUnit) =
      matrixFlag (g * diskRotationUnit a t).val
        ((Matrix.isUnit_iff_isUnit_det _).mp (g * diskRotationUnit a t).isUnit)) : z = t := by
  have hcancel := congrArg (fun F : CoordinateFlag ℂ n =>
    F.transport (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ).toLinearEquiv' (g⁻¹).isUnit.invertible)) heq
  rw [matrixFlag_units_transport, matrixFlag_units_transport] at hcancel
  simp only [inv_mul_cancel_left] at hcancel
  exact diskColumnRatio_injective hz ht (diskRotationFlag_ratio a hz.2 ht.2 hcancel)

end CompactIncidence
