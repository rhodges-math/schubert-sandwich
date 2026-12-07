import SchubertSandwich.AnalyticNullSets.BinomialIdentities

/-! # The scalar value of the binomial square-root series

For a real argument in the unit interval, the complex binomial series equals
the positive real scalar square root, embedded in the complex field.
-/

namespace AnalyticNullSets

open FormalMultilinearSeries
open scoped ENNReal

/-- The binomial square-root series at a real argument is the positive real square root. -/
theorem binomialSqrt_ofReal {x : ℝ} (hx : |x| < 1) :
    binomialSqrt (𝕜 := ℂ) (x : ℂ) = (Real.sqrt (1 - x) : ℂ) := by
  have hball : -(x : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa only [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real,
      Real.norm_eq_abs] using hx
  have hsum := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℂ))).sum hball
  have hvalue : binomialSqrt (𝕜 := ℂ) (x : ℂ) = (1 - (x : ℂ)) ^ (1 / 2 : ℂ) := by
    simpa only [zero_add, binomialSqrt, binomialPower, sub_eq_add_neg] using hsum.symm
  rw [hvalue]
  have hpositive : 0 ≤ 1 - x := by linarith [(le_abs_self x).trans hx.le]
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hhalf, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hpositive,
    ← Real.sqrt_eq_rpow]

end AnalyticNullSets
