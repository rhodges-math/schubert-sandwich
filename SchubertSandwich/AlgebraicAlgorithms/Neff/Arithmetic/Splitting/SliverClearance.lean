
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-! # Quantitative clearance of the middle ray in a vacant slope band -/

namespace PolynomialSystems

private theorem abs_im_add_weighted_abs_re_le_norm (z : ℂ) {weight : ℝ} (hw : 0 ≤ weight) :
    |z.im| + weight * |z.re| ≤ Real.sqrt (1 + weight ^ 2) * ‖z‖ := by
  have h : ‖z‖ ^ 2 = |z.re| ^ 2 + |z.im| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq_abs, sq_abs, pow_two, pow_two]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), h]
  nlinarith only [sq_nonneg (|z.re| - weight * |z.im|)]

private noncomputable def slopeResidual (x slope : ℝ) (z : ℂ) : ℝ :=
  |z.im| - slope * |z.re - x|

private theorem slopeResidual_difference_le {x slope : ℝ} (hs : 0 ≤ slope) (z r : ℂ) :
    |slopeResidual x slope z - slopeResidual x slope r| ≤
      Real.sqrt (1 + slope ^ 2) * ‖z - r‖ := by
  have hre : abs (|z.re - x| - |r.re - x|) ≤ |(z - r).re| := by
    rw [Complex.sub_re]
    convert abs_abs_sub_abs_le_abs_sub (z.re - x) (r.re - x) using 1
    rw [sub_sub_sub_cancel_right]
  have him : abs (|z.im| - |r.im|) ≤ |(z - r).im| := by
    rw [Complex.sub_im]
    exact abs_abs_sub_abs_le_abs_sub _ _
  calc
    _ = |(|z.im| - |r.im|) + -(slope * (|z.re - x| - |r.re - x|))| := by
      congr 1
      unfold slopeResidual
      ring
    _ ≤ abs (|z.im| - |r.im|) + slope * abs (|z.re - x| - |r.re - x|) := by
      simpa only [abs_neg, abs_mul, abs_of_nonneg hs] using
        abs_add_le (|z.im| - |r.im|) (-(slope * (|z.re - x| - |r.re - x|)))
    _ ≤ |(z - r).im| + slope * |(z - r).re| :=
      add_le_add him (mul_le_mul_of_nonneg_left hre hs)
    _ ≤ _ := abs_im_add_weighted_abs_re_le_norm _ hs

/-- The middle ray stays quantitatively separated from every point outside the
closed band. The absolute coordinates handle all reflected rays together. -/
theorem vacantSlopeBand_clearance {low high bound center : ℝ} (hlo : 0 ≤ low)
    (h₁ : low ≤ high) (h₂ : high ≤ bound) {z root : ℂ}
    (hz : |z.im| = (low + high) / 2 * |z.re - center|)
    (hroot : |root.im| < low * |root.re - center| ∨
      high * |root.re - center| < |root.im|) :
    (high - low) / 2 * |z.re - center| ≤ Real.sqrt (1 + bound ^ 2) * ‖z - root‖ := by
  have upperSqrt (weight : ℝ) (hw : 0 ≤ weight) (hb : weight ≤ bound) :
      Real.sqrt (1 + weight ^ 2) ≤ Real.sqrt (1 + bound ^ 2) :=
    Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ hw hb 2) _)
  rcases hroot with hroot | hroot
  · calc
      _ ≤ slopeResidual center low z - slopeResidual center low root := by
        unfold slopeResidual
        rw [hz]
        linarith
      _ ≤ |slopeResidual center low z - slopeResidual center low root| := le_abs_self _
      _ ≤ _ := (slopeResidual_difference_le hlo _ _).trans
        (mul_le_mul_of_nonneg_right (upperSqrt _ hlo (h₁.trans h₂)) (norm_nonneg _))
  · calc
      _ ≤ slopeResidual center high root - slopeResidual center high z := by
        unfold slopeResidual
        rw [hz]
        linarith
      _ ≤ |slopeResidual center high root - slopeResidual center high z| := le_abs_self _
      _ ≤ _ := by
        have hhi := hlo.trans h₁
        have h := (slopeResidual_difference_le (x := center) hhi root z).trans
          (mul_le_mul_of_nonneg_right (upperSqrt _ hhi h₂) (norm_nonneg _))
        rwa [norm_sub_rev] at h

end PolynomialSystems
