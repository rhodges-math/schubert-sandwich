import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourTriangle
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourNewton
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Enclosed power sums from the logarithmic derivative -/

namespace PolynomialSystems

open Complex Set MeasureTheory Polynomial
open scoped Classical

noncomputable section

/-- Continuity of the integrand on one directed side, using the segment parameter. -/
def ContinuousOnContourSide (a b : ℂ) (f : ℂ → ℂ) : Prop :=
  ContinuousOn (fun t : ℝ => f (contourPoint a b t)) (uIcc (0 : ℝ) 1)

/-- A continuous integrand remains continuous after restriction to the parametrized edge. -/
theorem continuousOnContourSide_of_continuous {a b : ℂ} {f : ℂ → ℂ}
    (h : Continuous f) : ContinuousOnContourSide a b f :=
  (h.comp (continuous_contourPoint a b)).continuousOn

/-- Agreement along the segment suffices for equality of integrals. -/
theorem contourSegmentIntegral_congr {a b : ℂ} {f g : ℂ → ℂ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, f (contourPoint a b t) = g (contourPoint a b t)) :
    contourSegmentIntegral a b f = contourSegmentIntegral a b g := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun t ht => congrArg (· * (b - a)) (h t ht)

/-- Finite sums of continuous edge integrands integrate term by term. -/
theorem contourSegmentIntegral_finsetSum {ι : Type*} (s : Finset ι)
    (a b : ℂ) (f : ι → ℂ → ℂ) (h : ∀ i ∈ s, ContinuousOnContourSide a b (f i)) :
    contourSegmentIntegral a b (fun z => ∑ i ∈ s, f i z) =
      ∑ i ∈ s, contourSegmentIntegral a b (f i) := by
  have hi (i : ι) (hi : i ∈ s) : IntervalIntegrable
      (fun t : ℝ => f i (contourPoint a b t) * (b - a)) volume 0 1 :=
    ((h i hi).mul continuousOn_const).intervalIntegrable
  simp only [contourSegmentIntegral, Finset.sum_mul, intervalIntegral.integral_finsetSum hi]

/-- A constant complex factor can be pulled outside a segment integral. -/
theorem contourSegmentIntegral_mul (a b d : ℂ) (f : ℂ → ℂ) :
    contourSegmentIntegral a b (fun z => d * f z) = d * contourSegmentIntegral a b f := by
  simp only [contourSegmentIntegral, mul_assoc, intervalIntegral.integral_const_mul]

/-- The integral of two continuous edge integrands is additive. -/
theorem contourSegmentIntegral_add {a b : ℂ} {f g : ℂ → ℂ}
    (hf : ContinuousOnContourSide a b f) (hg : ContinuousOnContourSide a b g) :
    contourSegmentIntegral a b (fun z => f z + g z) =
      contourSegmentIntegral a b f + contourSegmentIntegral a b g := by
  simp only [contourSegmentIntegral, add_mul]
  exact intervalIntegral.integral_add (hf.mul continuousOn_const).intervalIntegrable
    (hg.mul continuousOn_const).intervalIntegrable

/-- The reciprocal displacement is continuous on an edge that avoids its pole. -/
theorem inverse_continuousOnContourSide {a b r : ℂ} (h : ContourAvoids a b r) :
    ContinuousOnContourSide a b (fun z => (z - r)⁻¹) := by
  apply ContinuousOn.inv₀ ((continuous_contourPoint a b).continuousOn.sub continuousOn_const)
  rw [uIcc_of_le zero_le_one]
  exact fun t ht => sub_ne_zero.mpr (h t ht)

private theorem triangle_integral_finsetSum {ι : Type*} (T : ContourTriangle) (s : Finset ι)
    (f : ι → ℂ → ℂ)
    (h : ∀ i ∈ s, ContinuousOnContourSide T.first T.second (f i) ∧
      ContinuousOnContourSide T.second T.third (f i) ∧
      ContinuousOnContourSide T.third T.first (f i)) :
    T.integral (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, T.integral (f i) := by
  unfold ContourTriangle.integral
  rw [contourSegmentIntegral_finsetSum s _ _ f (fun i hi => (h i hi).1),
    contourSegmentIntegral_finsetSum s _ _ f (fun i hi => (h i hi).2.1),
    contourSegmentIntegral_finsetSum s _ _ f (fun i hi => (h i hi).2.2)]
  simp only [Finset.sum_add_distrib]

private theorem triangleIntegral_eval (T : ContourTriangle) (p : ℂ[X]) :
    T.integral (fun z => p.eval z) = 0 := by
  have heval := funext (Polynomial.eval_eq_sum_range (p := p))
  rw [heval, triangle_integral_finsetSum T (Finset.range (p.natDegree + 1))]
  · apply Finset.sum_eq_zero
    intro i _
    simp only [ContourTriangle.integral, contourSegmentIntegral_mul]
    have hpow (a b : ℂ) :
        contourSegmentIntegral a b (fun z => z ^ i) =
          (b ^ (i + 1) - a ^ (i + 1)) / ((i : ℂ) + 1) := by
      simpa only [sub_zero] using contourSegmentIntegral_shifted_pow a b 0 i
    rw [hpow, hpow, hpow]
    ring
  · intro i _
    have h : Continuous (fun z : ℂ => p.coeff i * z ^ i) := by fun_prop
    exact ⟨continuousOnContourSide_of_continuous h, continuousOnContourSide_of_continuous h,
      continuousOnContourSide_of_continuous h⟩

private def powerRemainder (r : ℂ) : ℕ → ℂ[X]
  | 0 => 0
  | j + 1 => X * powerRemainder r j + C (r ^ j)

private theorem powerRemainder_eval (r z : ℂ) (j : ℕ) :
    (z - r) * (powerRemainder r j).eval z = z ^ j - r ^ j := by
  induction j with
  | zero => simp [powerRemainder]
  | succ j ih =>
    simp only [powerRemainder, eval_add, eval_mul, eval_X, eval_C, pow_succ]
    linear_combination z * ih

private theorem power_pole_split (r z : ℂ) (j : ℕ) (h : z ≠ r) :
    z ^ j * (z - r)⁻¹ = (powerRemainder r j).eval z + r ^ j * (z - r)⁻¹ := by
  field_simp [sub_ne_zero.mpr h]
  linear_combination -(powerRemainder_eval r z j)

private theorem triangleIntegral_power_pole (T : ContourTriangle) (r : ℂ) (j : ℕ)
    (h : T.Avoids r) :
    T.integral (fun z => z ^ j * (z - r)⁻¹) = r ^ j * T.integral (fun z => (z - r)⁻¹) := by
  have heval (a b : ℂ) : ContinuousOnContourSide a b (powerRemainder r j).eval :=
    continuousOnContourSide_of_continuous (powerRemainder r j).differentiable.continuous
  have hh {a b : ℂ} (hab : ContourAvoids a b r) :
      contourSegmentIntegral a b (fun z => z ^ j * (z - r)⁻¹) =
        contourSegmentIntegral a b (powerRemainder r j).eval +
          r ^ j * contourSegmentIntegral a b (fun z => (z - r)⁻¹) := by
    have hsplit :
        contourSegmentIntegral a b (fun z => z ^ j * (z - r)⁻¹) =
          contourSegmentIntegral a b (fun z =>
            (powerRemainder r j).eval z + r ^ j * (z - r)⁻¹) :=
      contourSegmentIntegral_congr (fun t ht =>
        power_pole_split r (contourPoint a b t) j (hab t ht))
    have hpole : ContinuousOnContourSide a b (fun z => r ^ j * (z - r)⁻¹) := by
      unfold ContinuousOnContourSide
      exact continuousOn_const.mul (inverse_continuousOnContourSide hab)
    rw [hsplit, contourSegmentIntegral_add (heval a b) hpole, contourSegmentIntegral_mul]
  have hpoly := triangleIntegral_eval T (powerRemainder r j)
  unfold ContourTriangle.integral at hpoly ⊢
  rw [hh h.1, hh h.2.1, hh h.2.2]
  linear_combination hpoly

/-- The logarithmic derivative counts every indexed root with its multiplicity. -/
theorem polynomial_logDerivative_factors {ι : Type*} [Fintype ι] (q : ℂ[X])
    (roots : ι → ℂ) (lead z : ℂ) (hlead : lead ≠ 0)
    (hq : q = C lead * ∏ i, (X - C (roots i))) (hz : ∀ i, z ≠ roots i) :
    q.derivative.eval z / q.eval z = ∑ i, (z - roots i)⁻¹ := by
  have heval : q.eval = fun w => lead * ∏ i, (w - roots i) := by
    funext w
    simp [hq, eval_prod]
  rw [← q.deriv, ← logDeriv_apply, heval, logDeriv_const_mul _ _ hlead, logDeriv_fun_prod]
  · apply Finset.sum_congr rfl
    intro i _
    rw [logDeriv_apply, ((hasDerivAt_id' z).sub_const (roots i)).deriv, one_div]
  · exact fun i _ => sub_ne_zero.mpr (hz i)
  · intro i _
    fun_prop

/-- Neff's contour integral recovers precisely the enclosed power sum. -/
theorem ContourTriangle.powerMoment {ι : Type*} [Fintype ι] (T : ContourTriangle)
    (harea : 0 < orientedSide T.first T.second T.third) (q : ℂ[X])
    (roots : ι → ℂ) (lead : ℂ) (hlead : lead ≠ 0)
    (hq : q = C lead * ∏ i, (X - C (roots i))) (havoid : ∀ i, T.Avoids (roots i)) (j : ℕ) :
    T.integral (fun z => z ^ j * (q.derivative.eval z / q.eval z)) /
      ((2 : ℂ) * Real.pi * Complex.I) =
      ∑ i ∈ Finset.univ with T.Inside (roots i), roots i ^ j := by
  classical
  let κ := (2 : ℂ) * Real.pi * Complex.I
  have hκ : κ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hpole (a b : ℂ) (hside : ∀ i, ContourAvoids a b (roots i)) :
      contourSegmentIntegral a b (fun z => z ^ j * (q.derivative.eval z / q.eval z)) =
        contourSegmentIntegral a b (fun z => ∑ i, z ^ j * (z - roots i)⁻¹) := by
    apply contourSegmentIntegral_congr
    intro t ht
    rw [polynomial_logDerivative_factors q roots lead _ hlead hq (fun i => hside i t ht),
      Finset.mul_sum]
  have heq : T.integral (fun z => z ^ j * (q.derivative.eval z / q.eval z)) =
      T.integral (fun z => ∑ i, z ^ j * (z - roots i)⁻¹) := by
    simp only [ContourTriangle.integral, hpole _ _ (fun i => (havoid i).1),
      hpole _ _ (fun i => (havoid i).2.1), hpole _ _ (fun i => (havoid i).2.2)]
  rw [heq, triangle_integral_finsetSum T Finset.univ]
  · change _ / κ = _
    apply (div_eq_iff hκ).mpr
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [triangleIntegral_power_pole T (roots i) j (havoid i),
      T.integral_inv_sub (roots i) harea (havoid i)]
    split_ifs <;> simp [κ]
  · intro i _
    have hcont (a b : ℂ) (hab : ContourAvoids a b (roots i)) :
        ContinuousOnContourSide a b (fun z => z ^ j * (z - roots i)⁻¹) :=
      (continuousOnContourSide_of_continuous (continuous_id.pow j)).mul
        (inverse_continuousOnContourSide hab)
    exact ⟨hcont _ _ (havoid i).1, hcont _ _ (havoid i).2.1, hcont _ _ (havoid i).2.2⟩

end

end PolynomialSystems
