
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Panel.Partition
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.Pi

/-! # Quantitative power-moment approximation by contour panels -/

namespace PolynomialSystems

open Complex Polynomial Finset Set Metric
open scoped Polynomial BigOperators

/-- The logarithmic derivative multiplied by the moment monomial. -/
noncomputable def neffMomentIntegrand (q : ℂ[X]) (moment : ℕ) (z : ℂ) : ℂ :=
  z ^ moment * (q.derivative.eval z / q.eval z)

private theorem segmentMoment_continuous_of_avoid {ι : Type*} [Fintype ι]
    {q : ℂ[X]} (roots : ι → ℂ) (lead : ℂ) (hlead : lead ≠ 0)
    (hq : q = C lead * ∏ i, (X - C (roots i))) {a b : ℂ}
    (havoid : ∀ i, ContourAvoids a b (roots i)) (moment : ℕ) :
    ContinuousOnContourSide a b (neffMomentIntegrand q moment) := by
  have hne : ∀ t ∈ uIcc (0 : ℝ) 1, q.eval (contourPoint a b t) ≠ 0 := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [hq]
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    exact mul_ne_zero hlead (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (havoid i t ht))
  unfold ContinuousOnContourSide neffMomentIntegrand
  exact ((continuous_contourPoint a b).pow moment).continuousOn.mul
    ((q.derivative.differentiable.continuous.comp (continuous_contourPoint a b)).continuousOn.div
      (q.differentiable.continuous.comp (continuous_contourPoint a b)).continuousOn hne)

/-- A uniformly bounded family of root-free analytic disks gives a single contour
side error bound when the Taylor contributions are summed over a partition. -/
theorem contourPanelSum_moment_error {ι : Type*} [Fintype ι] {q : ℂ[X]} (roots : ι → ℂ)
    (lead : ℂ) (hlead : lead ≠ 0) (hq : q = C lead * ∏ i, (X - C (roots i))) {a b : ℂ}
    (havoid : ∀ i, ContourAvoids a b (roots i)) (count degree moment : ℕ) (t d : ℕ → ℝ)
    (hzero : t 0 = 0) (hone : t count = 1)
    (ht : ∀ i ≤ count, t i ∈ Icc (0 : ℝ) 1) (hmono : ∀ i < count, t i ≤ t (i + 1))
    {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ)
    (hd : ∀ i < count, δ ≤ d i)
    (hlen : ∀ i < count, ‖contourPoint a b (t (i + 1)) - contourPoint a b (t i)‖ ≤ d i)
    (hnear : ∀ i < count, ‖contourPoint a b (t i)‖ + 2 * d i ≤ B)
    (hsep : ∀ i < count, ∀ j, 4 * d i ≤ ‖contourPoint a b (t i) - roots j‖) :
    ‖contourSegmentIntegral a b (neffMomentIntegrand q moment) -
      contourPanelSum a b (neffMomentIntegrand q moment) count degree t‖ ≤
      (((Fintype.card ι : ℝ) * B ^ moment / (2 * δ)) * (1 / 2 : ℝ) ^ degree) * ‖b - a‖ := by
  let f := neffMomentIntegrand q moment
  let M := (Fintype.card ι : ℝ) * B ^ moment / (2 * δ)
  have hf : ContinuousOnContourSide a b f :=
    segmentMoment_continuous_of_avoid roots lead hlead hq havoid moment
  have hsum := contourSegmentIntegral_partition hf count t hzero hone ht
  change ‖contourSegmentIntegral a b f - contourPanelSum a b f count degree t‖ ≤ _
  rw [← hsum, contourPanelSum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range count, (M * (1 / 2 : ℝ) ^ degree) *
        ‖contourPoint a b (t (i + 1)) - contourPoint a b (t i)‖ := by
      apply Finset.sum_le_sum
      intro i hi
      have h := Finset.mem_range.mp hi
      let start := contourPoint a b (t i)
      let stop := contourPoint a b (t (i + 1))
      have hdi : 0 < d i := hδ.trans_le (hd i h)
      have hlocal := contourSegmentIntegral_moment_error roots lead hlead hq start stop
        (d i) hdi (hlen i h) (hsep i h) moment degree
      change ‖contourSegmentIntegral start stop f -
          contourSegmentIntegral start stop (contourTaylor f start degree)‖ ≤
        (((Fintype.card ι : ℝ) * (‖start‖ + 2 * d i) ^ moment / (2 * d i)) *
          (1 / 2 : ℝ) ^ degree) * ‖stop - start‖ at hlocal
      refine hlocal.trans ?_
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold M
      have hn : 0 ≤ ‖start‖ + 2 * d i := by positivity
      have hp := pow_le_pow_left₀ hn (hnear i h) moment
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hp (by positivity))
        (by positivity) (by linarith [hd i h])
    _ = _ := by rw [← Finset.mul_sum, contourSegment_length_partition a b count t hzero hone hmono]

/-- Replacing the normalization constant by a positive rational approximation
preserves a quantitative error bound on the enclosed moment. -/
theorem norm_approximateContourMoment_sub_le {actual approx moment : ℂ} {πapprox ε E : ℝ}
    (hπ : 2 ≤ πapprox) (hπerror : |πapprox - Real.pi| ≤ ε)
    (hvalue : actual / ((2 : ℂ) * Real.pi * Complex.I) = moment)
    (herror : ‖approx - actual‖ ≤ E) :
    ‖approx / ((2 : ℂ) * πapprox * Complex.I) - moment‖ ≤ E + ε * ‖moment‖ := by
  let c := (2 : ℂ) * πapprox * Complex.I
  let c' := (2 : ℂ) * Real.pi * Complex.I
  have hc : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (by linarith)))
      Complex.I_ne_zero
  have hc' : c' ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have ha : actual = moment * c' := (div_eq_iff hc').mp hvalue
  change ‖approx / c - moment‖ ≤ _
  have he : approx / c - moment = ((approx - actual) + (c' - c) * moment) / c := by
    rw [ha]
    field_simp [hc]
    ring
  have hnc : ‖c‖ = 2 * πapprox := by
    simp [c, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ πapprox)]
  have hnc' : ‖c' - c‖ = 2 * |πapprox - Real.pi| := by
    have h : c' - c = (2 : ℂ) * ((↑(Real.pi - πapprox) : ℂ)) * Complex.I := by
      unfold c c'
      push_cast
      ring
    rw [h, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    norm_num
  rw [he, norm_div, hnc]
  apply (div_le_iff₀ (by linarith : 0 < 2 * πapprox)).mpr
  have hE : 0 ≤ E := (norm_nonneg _).trans herror
  have hε : 0 ≤ ε := (abs_nonneg _).trans hπerror
  calc
    _ ≤ ‖approx - actual‖ + ‖(c' - c) * moment‖ := norm_add_le _ _
    _ ≤ E + 2 * ε * ‖moment‖ := by
      rw [norm_mul, hnc']
      nlinarith [mul_le_mul_of_nonneg_right hπerror (norm_nonneg moment)]
    _ ≤ (E + ε * ‖moment‖) * (2 * πapprox) := by
      have h₂ : E + 2 * ε * ‖moment‖ ≤ 2 * (E + ε * ‖moment‖) := by linarith
      have hnonneg := add_nonneg hE (mul_nonneg hε (norm_nonneg moment))
      have hm : 0 ≤ πapprox - 1 := by linarith
      refine h₂.trans ?_
      nlinarith [mul_nonneg hnonneg hm]

end PolynomialSystems
