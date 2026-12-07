import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Integration along an oriented complex segment -/

namespace PolynomialSystems

open Complex Set MeasureTheory

noncomputable section

/-- Affine parameterization of the oriented segment from `a` to `b`. -/
def contourPoint (a b : ℂ) (t : ℝ) : ℂ :=
  a + (t : ℂ) * (b - a)

/-- The contour starts at the first endpoint when the real parameter is zero. -/
@[simp] theorem contourPoint_zero (a b : ℂ) : contourPoint a b 0 = a := by
  simp [contourPoint]

/-- The contour reaches the second endpoint when the real parameter is one. -/
@[simp] theorem contourPoint_one (a b : ℂ) : contourPoint a b 1 = b := by
  simp [contourPoint]

/-- The affine segment has constant derivative equal to the endpoint difference. -/
theorem contourPoint_hasDerivAt (a b : ℂ) (t : ℝ) :
    HasDerivAt (contourPoint a b) (b - a) t := by
  exact ((hasDerivAt_mul_const (x := (t : ℂ)) (b - a)).const_add a).comp_ofReal

/-- The affine segment gives a continuous path between the endpoints. -/
theorem continuous_contourPoint (a b : ℂ) : Continuous (contourPoint a b) :=
  continuous_iff_continuousAt.mpr fun t => (contourPoint_hasDerivAt a b t).continuousAt

/-- The complex integral on a segment with its orientation from `a` to `b`. -/
def contourSegmentIntegral (a b : ℂ) (f : ℂ → ℂ) : ℂ :=
  ∫ t : ℝ in 0..1, f (contourPoint a b t) * (b - a)

/-- The inverse kernel is well defined at every point of this segment. -/
def ContourAvoids (a b root : ℂ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, contourPoint a b t ≠ root

/-- The first endpoint of a root-free segment is distinct from the excluded root. -/
theorem ContourAvoids.left_ne {a b root : ℂ} (h : ContourAvoids a b root) : a ≠ root := by
  simpa only [contourPoint_zero] using h 0 (by norm_num)

/-- The second endpoint of a root-free segment is distinct from the excluded root. -/
theorem ContourAvoids.right_ne {a b root : ℂ} (h : ContourAvoids a b root) : b ≠ root := by
  simpa only [contourPoint_one] using h 1 (by norm_num)

private theorem contourPoint_ratio (a b root : ℂ) (t : ℝ) (ha : a ≠ root) :
    (contourPoint a b t - root) / (a - root) =
      contourPoint 1 ((b - root) / (a - root)) t := by
  unfold contourPoint
  field_simp [sub_ne_zero.mpr ha]
  ring

/-- A root-free segment has an endpoint ratio off the principal logarithm's cut. -/
theorem endpointRatio_mem_slitPlane {a b root : ℂ} (h : ContourAvoids a b root) :
    (b - root) / (a - root) ∈ Complex.slitPlane := by
  let q := (b - root) / (a - root)
  change q ∈ Complex.slitPlane
  by_contra hbad
  have hcoords : q.re ≤ 0 ∧ q.im = 0 := by
    simpa only [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] using hbad
  let t : ℝ := 1 / (1 - q.re)
  have hden : 0 < 1 - q.re := by linarith [hcoords.1]
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg zero_le_one hden.le, (div_le_one hden).mpr (by linarith [hcoords.1])⟩
  have hreal : (q.re : ℂ) = q := by
    apply Complex.ext
    · simp
    · simp [hcoords.2]
  have hzero : 1 + t * (q.re - 1) = 0 := by
    dsimp only [t]
    field_simp [hden.ne']
    ring
  have hnorm : contourPoint 1 q t = 0 := by
    calc
      contourPoint 1 q t = (↑(1 + t * (q.re - 1) : ℝ) : ℂ) := by
        simp only [contourPoint, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
          Complex.ofReal_one, hreal]
      _ = 0 := by rw [hzero, Complex.ofReal_zero]
  have hqzero : (contourPoint a b t - root) / (a - root) = 0 :=
    (contourPoint_ratio a b root t h.left_ne).trans hnorm
  exact h t ht (sub_eq_zero.mp ((div_eq_zero_iff.mp hqzero).resolve_right (sub_ne_zero.mpr
    h.left_ne)))

private theorem contourPoint_one_slitPlane {q : ℂ} (hq : q ∈ Complex.slitPlane)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    contourPoint 1 q t ∈ Complex.slitPlane := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [Complex.mem_slitPlane_iff]
  rw [Complex.mem_slitPlane_iff] at hq ⊢
  have hre : (contourPoint 1 q t).re = 1 + t * (q.re - 1) := by
    simp [contourPoint, Complex.mul_re]
  have him : (contourPoint 1 q t).im = t * q.im := by
    simp [contourPoint, Complex.mul_im]
  rcases hq with hq | hq
  · left
    rw [hre]
    have htpos : 0 < t := lt_of_le_of_ne ht.1 ht0.symm
    nlinarith [ht.2, mul_pos htpos hq]
  · right
    rw [him]
    exact mul_ne_zero ht0 hq

/-- Normalizing the displaced path by its initial value keeps it in the principal logarithm
domain. -/
theorem contourPoint_ratio_mem_slitPlane {a b r : ℂ} (h : ContourAvoids a b r)
    {t : ℝ} (ht : t ∈ Icc 0 1) : (contourPoint a b t - r) / (a - r) ∈ slitPlane := by
  rw [contourPoint_ratio a b r t h.left_ne]
  exact contourPoint_one_slitPlane (endpointRatio_mem_slitPlane h) ht

/-- Integrating the simple pole on a root-free segment gives the principal log of the ratio. -/
theorem contourSegmentIntegral_inv_sub {a b root : ℂ} (h : ContourAvoids a b root) :
    contourSegmentIntegral a b (fun z => (z - root)⁻¹) =
      Complex.log ((b - root) / (a - root)) := by
  let F := fun t : ℝ => Complex.log ((contourPoint a b t - root) / (a - root))
  have ha : a - root ≠ 0 := sub_ne_zero.mpr h.left_ne
  have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt F ((contourPoint a b t - root)⁻¹ * (b - a)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hz : (contourPoint a b t - root) / (a - root) ∈ slitPlane := by
      exact contourPoint_ratio_mem_slitPlane h ht
    have hd := (((contourPoint_hasDerivAt a b t).sub_const root).div_const
      (a - root)).clog_real hz
    convert hd using 1
    field_simp [ha, sub_ne_zero.mpr (h t ht)]
  have hcont : ContinuousOn (fun t : ℝ => (contourPoint a b t - root)⁻¹ * (b - a))
      (uIcc (0 : ℝ) 1) := by
    apply ContinuousOn.mul _ continuousOn_const
    apply ContinuousOn.inv₀ ((continuous_contourPoint a b).continuousOn.sub continuousOn_const)
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => sub_ne_zero.mpr (h t ht)
  rw [contourSegmentIntegral, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hcont.intervalIntegrable)]
  simp only [F, contourPoint_one, contourPoint_zero, div_self ha, Complex.log_one, sub_zero]

/-- The integral of a centered monomial uses endpoint offsets from its center. -/
theorem contourSegmentIntegral_shifted_pow (a b center : ℂ) (j : ℕ) :
    contourSegmentIntegral a b (fun z => (z - center) ^ j) =
      ((b - center) ^ (j + 1) - (a - center) ^ (j + 1)) / ((j : ℂ) + 1) := by
  let F := fun t : ℝ => (contourPoint a b t - center) ^ (j + 1) / ((j : ℂ) + 1)
  have hj : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast j.succ_ne_zero
  have hd (t : ℝ) (_ : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt F ((contourPoint a b t - center) ^ j * (b - a)) t := by
    have hd := (((contourPoint_hasDerivAt a b t).sub_const center).fun_pow (j + 1)).div_const
      ((j : ℂ) + 1)
    convert hd using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    field_simp [hj]
  have hcont : Continuous fun t : ℝ => (contourPoint a b t - center) ^ j * (b - a) :=
    (((continuous_contourPoint a b).sub continuous_const).pow j).mul continuous_const
  rw [contourSegmentIntegral, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hcont.intervalIntegrable _ _)]
  simp only [F, contourPoint_one, contourPoint_zero, sub_div]

end

end PolynomialSystems
