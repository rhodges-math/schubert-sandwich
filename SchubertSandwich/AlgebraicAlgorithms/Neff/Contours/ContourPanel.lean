import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourMoments
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourTaylor

/-! # Taylor panels and their integral errors -/

namespace PolynomialSystems

open Complex Set Metric Finset MeasureTheory Polynomial

noncomputable section

private theorem norm_contourPoint_sub_left (a b : ℂ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ‖contourPoint a b t - a‖ ≤ ‖b - a‖ := by
  rw [contourPoint, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

/-- A bound on the pointwise difference bounds the integral difference by the side length. -/
theorem contourSegmentIntegral_sub_le {a b : ℂ} {f g : ℂ → ℂ} {M : ℝ}
    (hf : ContinuousOnContourSide a b f) (hg : ContinuousOnContourSide a b g)
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, ‖f (contourPoint a b t) - g (contourPoint a b t)‖ ≤ M) :
    ‖contourSegmentIntegral a b f - contourSegmentIntegral a b g‖ ≤ M * ‖b - a‖ := by
  have hfi : IntervalIntegrable (fun t : ℝ => f (contourPoint a b t) * (b - a)) volume 0 1 := by
    exact (hf.mul continuousOn_const).intervalIntegrable
  have hgi : IntervalIntegrable (fun t : ℝ => g (contourPoint a b t) * (b - a)) volume 0 1 := by
    exact (hg.mul continuousOn_const).intervalIntegrable
  simp only [contourSegmentIntegral, ← intervalIntegral.integral_sub hfi hgi]
  have hb (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) :
      ‖f (contourPoint a b t) * (b - a) - g (contourPoint a b t) * (b - a)‖ ≤
        M * ‖b - a‖ := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rw [← Set.uIcc_of_le zero_le_one]
      exact uIoc_subset_uIcc ht
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hfg t ht') (norm_nonneg _)
  simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const
    hb

/-- Integrate the centered Taylor polynomial by evaluating the centered antiderivative. -/
theorem contourSegmentIntegral_taylor (a b center : ℂ) (f : ℂ → ℂ) (degree : ℕ) :
    contourSegmentIntegral a b (contourTaylor f center degree) =
      ∑ j ∈ range (degree + 1),
        contourTaylorCoeff f center j *
          (((b - center) ^ (j + 1) - (a - center) ^ (j + 1)) / ((j : ℂ) + 1)) := by
  unfold contourTaylor
  rw [contourSegmentIntegral_finsetSum]
  · simp only [contourSegmentIntegral_mul, contourSegmentIntegral_shifted_pow]
  · intro j _
    apply continuousOnContourSide_of_continuous
    fun_prop

/-- The Taylor truncation error on a segment inside the half-radius disk. -/
theorem contourSegmentIntegral_taylor_error {a b : ℂ} {f : ℂ → ℂ} {d M : ℝ}
    (hd : 0 < d) (hdist : ‖b - a‖ ≤ d) (hMnonneg : 0 ≤ M)
    (hf : DiffContOnCl ℂ f (ball a (2 * d))) (hM : ∀ z ∈ sphere a (2 * d), ‖f z‖ ≤ M)
    (degree : ℕ) :
    ‖contourSegmentIntegral a b f -
      contourSegmentIntegral a b (contourTaylor f a degree)‖ ≤
      (M * (1 / 2 : ℝ) ^ degree) * ‖b - a‖ := by
  have hpoints (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖contourPoint a b t - a‖ ≤ d :=
    (norm_contourPoint_sub_left a b ht).trans hdist
  apply contourSegmentIntegral_sub_le
  · have hmap : MapsTo (contourPoint a b) (uIcc (0 : ℝ) 1) (ball a (2 * d)) := by
      rw [Set.uIcc_of_le zero_le_one]
      intro t ht
      rw [mem_ball_iff_norm]
      linarith [hpoints t ht]
    exact hf.differentiableOn.continuousOn.comp (continuous_contourPoint a b).continuousOn hmap
  · apply continuousOnContourSide_of_continuous
    unfold contourTaylor
    fun_prop
  · exact fun t ht => contourTaylor_remainder_le hd hMnonneg hf hM (hpoints t ht) degree

private theorem eval_ne_zero_of_factors {ι : Type*} [Fintype ι] {q : ℂ[X]} (roots : ι → ℂ)
    (lead : ℂ) (hlead : lead ≠ 0) (hq : q = C lead * ∏ i, (X - C (roots i))) {z : ℂ}
    (hz : ∀ i, z ≠ roots i) : q.eval z ≠ 0 := by
  rw [hq]
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  exact mul_ne_zero hlead (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hz i))

/-- Neff's integrand is bounded by the degree, a radius bound, and an inverse separation. -/
theorem norm_momentIntegrand_le {ι : Type*} [Fintype ι] {q : ℂ[X]} (roots : ι → ℂ)
    (lead : ℂ) (hlead : lead ≠ 0) (hq : q = C lead * ∏ i, (X - C (roots i)))
    (z : ℂ) (j : ℕ) (B δ : ℝ) (hδ : 0 < δ) (hB : ‖z‖ ≤ B)
    (hdist : ∀ i, δ ≤ ‖z - roots i‖) :
    ‖z ^ j * (q.derivative.eval z / q.eval z)‖ ≤ (Fintype.card ι : ℝ) * B ^ j / δ := by
  have hn i : z ≠ roots i := sub_ne_zero.mp (norm_pos_iff.mp (hδ.trans_le (hdist i)))
  rw [polynomial_logDerivative_factors q roots lead z hlead hq hn, norm_mul, norm_pow]
  have hsum : ‖∑ i, (z - roots i)⁻¹‖ ≤ (Fintype.card ι : ℝ) * δ⁻¹ := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ i, ‖(z - roots i)⁻¹‖ ≤ ∑ _ : ι, δ⁻¹ := by
        exact Finset.sum_le_sum fun i _ => by rw [norm_inv]; exact inv_anti₀ hδ (hdist i)
      _ = _ := by simp
  have hpow := pow_le_pow_left₀ (norm_nonneg z) hB j
  calc
    ‖z‖ ^ j * ‖∑ i, (z - roots i)⁻¹‖ ≤ B ^ j * ((Fintype.card ι : ℝ) * δ⁻¹) :=
      mul_le_mul hpow hsum (norm_nonneg _) (pow_nonneg ((norm_nonneg z).trans hB) _)
    _ = (Fintype.card ι : ℝ) * B ^ j / δ := by rw [div_eq_mul_inv]; ring

/-- A Taylor panel of length at most d and distance at least 4d from all roots. -/
theorem contourSegmentIntegral_moment_error {ι : Type*} [Fintype ι] {q : ℂ[X]}
    (roots : ι → ℂ) (lead : ℂ) (hlead : lead ≠ 0)
    (hq : q = C lead * ∏ i, (X - C (roots i))) (a b : ℂ) (d : ℝ) (hd : 0 < d)
    (hstep : ‖b - a‖ ≤ d) (hseparation : ∀ i, 4 * d ≤ ‖a - roots i‖)
    (j degree : ℕ) :
    let f := fun z : ℂ => z ^ j * (q.derivative.eval z / q.eval z)
    let M := (Fintype.card ι : ℝ) * (‖a‖ + 2 * d) ^ j / (2 * d)
    ‖contourSegmentIntegral a b f -
      contourSegmentIntegral a b (contourTaylor f a degree)‖ ≤
      (M * (1 / 2 : ℝ) ^ degree) * ‖b - a‖ := by
  dsimp only
  have hsep (z : ℂ) (hz : z ∈ closedBall a (2 * d)) (i : ι) : 2 * d ≤ ‖z - roots i‖ := by
    rw [mem_closedBall_iff_norm] at hz
    have hsplit : a - roots i = (a - z) + (z - roots i) := by ring
    have htriangle := norm_add_le (a - z) (z - roots i)
    rw [← hsplit, norm_sub_rev a z] at htriangle
    linarith [hseparation i]
  have hdiff : DifferentiableOn ℂ
      (fun z : ℂ => z ^ j * (q.derivative.eval z / q.eval z)) (closedBall a (2 * d)) := by
    apply (differentiable_id.pow j).differentiableOn.mul
    apply q.derivative.differentiableOn.div q.differentiableOn
    intro z hz
    exact eval_ne_zero_of_factors roots lead hlead hq fun i =>
      sub_ne_zero.mp (norm_pos_iff.mp ((by positivity : 0 < 2 * d).trans_le (hsep z hz i)))
  apply contourSegmentIntegral_taylor_error hd hstep (by positivity)
    ((hdiff.mono closure_ball_subset_closedBall).diffContOnCl)
  intro z hz
  have hz' : z ∈ closedBall a (2 * d) := sphere_subset_closedBall hz
  apply norm_momentIntegrand_le roots lead hlead hq z j _ _ (by positivity) _ (hsep z hz')
  have ha := norm_add_le (z - a) a
  rw [sub_add_cancel] at ha
  have hzdist := mem_closedBall_iff_norm.mp hz'
  linarith

end

end PolynomialSystems
