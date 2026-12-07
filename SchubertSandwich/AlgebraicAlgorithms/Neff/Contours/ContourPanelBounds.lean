
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.VerticalPanels
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.RayPartition

/-! # A common radius envelope for the contour panels -/

namespace PolynomialSystems

open Complex Set

/-- A segment panel sees only the endpoint radius and the length of the segment. -/
theorem norm_contourPoint_add_panel_le (a b : ℂ) {u v : ℝ}
    (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) (horder : u ≤ v) :
    ‖contourPoint a b u‖ + 2 * ‖contourPoint a b v - contourPoint a b u‖ ≤
      ‖a‖ + 3 * ‖b - a‖ := by
  have hcenter := norm_add_le a ((u : ℂ) * (b - a))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1] at hcenter
  have hstep : contourPoint a b v - contourPoint a b u = ((v - u : ℝ) : ℂ) * (b - a) := by
    simp only [contourPoint, Complex.ofReal_sub]
    ring
  have hpart : ‖contourPoint a b v - contourPoint a b u‖ ≤ ‖b - a‖ := by
    rw [hstep, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr horder)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hv.2, hu.1])
  exact (by
    change ‖a + (u : ℂ) * (b - a)‖ + 2 * ‖contourPoint a b v - contourPoint a b u‖ ≤ _
    linarith [mul_le_of_le_one_left (norm_nonneg (b - a)) hu.2])

/-- The norm of a splitting direction is bounded by its two coordinate magnitudes. -/
theorem neffSplitDirection_norm_bounds (right upper : Bool) {γ : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    1 ≤ ‖neffSplitDirection right upper γ‖ ∧ ‖neffSplitDirection right upper γ‖ ≤ 2 := by
  constructor
  · simpa only [neffSplitDirection_abs_re] using Complex.abs_re_le_norm (neffSplitDirection
      right upper γ)
  · have h := Complex.norm_le_abs_re_add_abs_im (neffSplitDirection right upper γ)
    rw [neffSplitDirection_abs_re, neffSplitDirection_abs_im right upper hγ] at h
    linarith

/-- Each oblique edge has length at most twice its horizontal extent. -/
theorem splittingOblique_length_le (right upper : Bool) (x : ℝ) {R γ : ℝ}
    (hR : 0 ≤ R) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ‖(x : ℂ) + (R : ℂ) * neffSplitDirection right upper γ - (x : ℂ)‖ ≤ 2 * R := by
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]
  exact (mul_le_mul_of_nonneg_left (neffSplitDirection_norm_bounds right upper hγ hγ₁).2
    hR).trans_eq
    (mul_comm _ _)

/-- Every vertex is inside the common radius cap plus twice the horizontal extent. -/
theorem splittingVertex_norm_le (right upper : Bool) {x R γ cap : ℝ} (hx : |x| ≤ cap)
    (hR : 0 ≤ R) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ‖(x : ℂ) + (R : ℂ) * neffSplitDirection right upper γ‖ ≤ cap + 2 * R := by
  have h := norm_add_le (x : ℂ) ((R : ℂ) * neffSplitDirection right upper γ)
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hR] at h
  linarith [mul_le_mul_of_nonneg_left (neffSplitDirection_norm_bounds right upper hγ hγ₁).2 hR]

end PolynomialSystems
