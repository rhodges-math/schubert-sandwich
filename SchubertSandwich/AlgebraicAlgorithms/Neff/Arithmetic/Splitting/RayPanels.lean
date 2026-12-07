
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.SliverClearance

/-! # Clearance of geometric panels on a splitting ray -/

namespace PolynomialSystems

open Complex

/-- Consecutive geometric sample points have step length at most a quarter
of the distance from the first point to each root outside the vacant band. -/
theorem splittingRay_step_le_quarter_distance
    {x low high bound radius step : ℝ} (hlow : 0 ≤ low) (hband : low ≤ high)
    (hbound : high ≤ bound) (hradius : 0 ≤ radius) (hstep : 0 ≤ step)
    (hsmall : 4 * step * (1 + bound ^ 2) ≤ (high - low) / 2)
    {direction root : ℂ} (hdre : |direction.re| = 1)
    (hdim : |direction.im| = (low + high) / 2)
    (hroot : |root.im| < low * |root.re - x| ∨ high * |root.re - x| < |root.im|) :
    let z := (x : ℂ) + (radius : ℂ) * direction
    let next := (x : ℂ) + (↑((1 + step) * radius) : ℂ) * direction
    4 * ‖next - z‖ ≤ ‖z - root‖ := by
  let z := (x : ℂ) + (radius : ℂ) * direction
  let next := (x : ℂ) + (↑((1 + step) * radius) : ℂ) * direction
  let m := (low + high) / 2
  let C := Real.sqrt (1 + bound ^ 2)
  have hm : 0 ≤ m := by dsimp [m]; linarith
  have hmB : m ≤ bound := by dsimp [m]; linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₂ : C ^ 2 = 1 + bound ^ 2 := Real.sq_sqrt (by positivity)
  have hre : |z.re - x| = radius := by
    have h : z.re - x = radius * direction.re := by
      simp [z, Complex.mul_re]
    rw [h, abs_mul, abs_of_nonneg hradius, hdre, mul_one]
  have him : |z.im| = m * |z.re - x| := by
    have h : z.im = radius * direction.im := by simp [z, Complex.mul_im]
    rw [h, abs_mul, abs_of_nonneg hradius, hdim, hre]
    exact mul_comm _ _
  have hsep : (high - low) / 2 * radius ≤ C * ‖z - root‖ := by
    simpa only [hre] using vacantSlopeBand_clearance hlow hband hbound him hroot
  have hNorm : ‖direction‖ = Real.sqrt (1 + m ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, ← pow_two, ← pow_two,
      ← sq_abs direction.re, ← sq_abs direction.im, hdre, hdim, one_pow]
  have hNormB : ‖direction‖ ≤ C := by
    rw [hNorm]
    exact Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ hm hmB 2) _)
  have hdelta : next - z = (↑(step * radius) : ℂ) * direction := by
    simp only [next, z, ofReal_add, ofReal_mul, ofReal_one]
    ring
  have hstepBound : ‖next - z‖ ≤ step * radius * C := by
    rw [hdelta, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hstep hradius)]
    exact mul_le_mul_of_nonneg_left hNormB (mul_nonneg hstep hradius)
  change 4 * ‖next - z‖ ≤ ‖z - root‖
  apply (mul_le_mul_iff_of_pos_right hC).mp
  calc
    _ ≤ (4 * (step * radius * C)) * C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstepBound (by norm_num)) hC.le
    _ = (4 * step * (1 + bound ^ 2)) * radius := by
      rw [← hC₂]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hsmall hradius).trans <|
      by simpa only [mul_comm C ‖z - root‖] using hsep

end PolynomialSystems
