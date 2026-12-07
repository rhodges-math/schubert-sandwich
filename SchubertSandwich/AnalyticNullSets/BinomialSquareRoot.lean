import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Binomial power series in Banach algebras

The scalar binomial radius transfers to a possibly noncommutative Banach algebra by the
positive-degree multilinear norm bound. The sum is analytic throughout the open unit ball.
-/

namespace AnalyticNullSets

open Set Filter FormalMultilinearSeries
open scoped Topology NNReal ENNReal

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedRing E] [NormedAlgebra 𝕜 E]

/-- Binomial power series have radius at least one in every normed algebra over ℝ or ℂ. -/
theorem binomial_radius_ge_one (a : 𝕜) : 1 ≤ (binomialSeries E a).radius := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  have hscalar : (r : ℝ≥0∞) < (binomialSeries 𝕜 a).radius :=
    hr.trans_le binomialSeries_radius_ge_one
  obtain ⟨C, _, hC⟩ := (binomialSeries 𝕜 a).norm_mul_pow_le_of_lt_radius hscalar
  apply (binomialSeries E a).le_radius_of_eventually_le C
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnorm : ‖binomialSeries E a n‖ ≤ ‖binomialSeries 𝕜 a n‖ := by
    simpa only [binomialSeries, ofScalars_norm] using
      ofScalars_norm_le E (Ring.choose a ·) n hn
  exact (mul_le_mul_of_nonneg_right hnorm (pow_nonneg r.coe_nonneg _)).trans (hC n)

/-- The binomial series sum, defined by its scalar-coefficient power series. -/
noncomputable def binomialPower (a : 𝕜) (x : E) : E := (binomialSeries E a).sum x

/-- The binomial power is the infinite sum of its scalar multiples of algebra powers. -/
theorem binomialPower_eq_tsum (a : 𝕜) (x : E) :
    binomialPower a x = ∑' n, Ring.choose a n • x ^ n := by
  exact ofScalars_sum_eq (Ring.choose a ·) x

private theorem mem_binomial_ball {a : 𝕜} {x : E} (hx : ‖x‖ < 1) :
    x ∈ Metric.eball (0 : E) (binomialSeries E a).radius := by
  apply Metric.eball_subset_eball (binomial_radius_ge_one a)
  rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
  simpa only [Metric.mem_ball, dist_zero_right] using hx

/-- The binomial series converges absolutely at every point of the open unit ball. -/
theorem binomialPower_summable_norm (a : 𝕜) {x : E} (hx : ‖x‖ < 1) :
    Summable (fun n => ‖Ring.choose a n • x ^ n‖) := by
  simpa only [binomialSeries, ofScalars_apply_eq] using
    (binomialSeries E a).summable_norm_apply (mem_binomial_ball hx)

variable [CompleteSpace E]

/-- The binomial series sum is analytic at every point of the open unit ball. -/
theorem binomialPower_analyticAt (a : 𝕜) {x : E} (hx : ‖x‖ < 1) :
    AnalyticAt 𝕜 (binomialPower a) x := by
  have hpositive : 0 < (binomialSeries E a).radius :=
    (by norm_num : (0 : ℝ≥0∞) < 1).trans_le (binomial_radius_ge_one a)
  exact ((binomialSeries E a).hasFPowerSeriesOnBall hpositive).analyticAt_of_mem
    (mem_binomial_ball hx)

end AnalyticNullSets
