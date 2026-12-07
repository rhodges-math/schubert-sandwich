import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.Quadrature
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourMoments

/-! # Error of the exact rational moment on a certified splitting band -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial Classical

/-- The rational panel sum approximates the power sum in the selected cone,
with explicit Taylor and normalization contributions. -/
theorem rationalSplitMoment_error {ι : Type*} [Fintype ι]
    (roots : ι → ℂ) {q : GaussianRational[X]} (lead : ℂ) (hlead : lead ≠ 0)
    (hfac : q.map GaussianRational.toComplex = C lead * ∏ i, (X - C (roots i)))
    (right : Bool) {x γ : ℚ} {cap low high bound : ℝ}
    (hx : |(x : ℝ)| ≤ cap) (hlow : 0 ≤ low) (hband : low < high)
    (hhigh : high ≤ bound) (hbound : bound ≤ 1)
    (hmid : (γ : ℝ) = (low + high) / 2)
    {denominator : ℕ} (hden : 0 < denominator) (precision samples degree moment piPrecision : ℕ)
    (hstep : 4 * (1 / (denominator : ℝ)) * (1 + bound ^ 2) ≤ (high - low) / 2)
    (hmin : 8 / (denominator : ℝ) ≤ (γ : ℝ))
    (hcap : 4 * cap ≤ neffGeometricRadius denominator precision samples)
    (hrootCap : ∀ i, |(roots i).re| ≤ cap)
    (hroot : ∀ i, |(roots i).im| < low * |(roots i).re - (x : ℝ)| ∨
      high * |(roots i).re - (x : ℝ)| < |(roots i).im|)
    (hcenter : ∀ i, 8 * (1 / 2 : ℝ) ^ precision ≤ ‖(↑(x : ℝ) : ℂ) - roots i‖) :
    let R := neffGeometricRadius denominator precision samples
    let B := cap + 8 * R
    let δ := (1 / 2 : ℝ) ^ precision / denominator
    let target := ∑ i ∈ univ with splittingCone right (x : ℝ) (γ : ℝ) (roots i), roots i ^ moment
    ‖GaussianRational.toComplex (rationalSplitMoment q right x γ denominator precision samples
      degree moment (piPrecision + 2)) - target‖ ≤
      (((Fintype.card ι : ℝ) * B ^ moment / (2 * δ)) * (1 / 2 : ℝ) ^ degree) * (6 * R) +
        ((1 / 2 : ℝ) ^ piPrecision / 2) * ‖target‖ := by
  let P := q.map GaussianRational.toComplex
  let R := neffGeometricRadius denominator precision samples
  let T := neffSplitTriangle right (x : ℝ) R (γ : ℝ)
  have hγ : 0 < (γ : ℝ) := by linarith
  have hc : 0 ≤ cap := (abs_nonneg _).trans hx
  have hR : 0 < R := by
    unfold R neffGeometricRadius
    have hd : (0 : ℝ) < denominator := by exact_mod_cast hden
    positivity
  have hrad : 2 * cap < R := by linarith
  have hRay (i : ι) : |(roots i).im| ≠ (γ : ℝ) * |(roots i).re - (x : ℝ)| := by
    have h₀ : low ≤ (γ : ℝ) := by linarith
    have h₁ : (γ : ℝ) ≤ high := by linarith
    exact (hroot i).elim
      (fun h => (h.trans_le (mul_le_mul_of_nonneg_right h₀ (abs_nonneg _))).ne)
      (fun h => ((mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans_lt h).ne')
  have havoid (i : ι) : T.Avoids (roots i) :=
    neffSplitTriangle_avoids right hx hrad hγ.le (hrootCap i) (hRay i)
  have havoid' (z : ℂ) (hz : ∀ i, z ≠ roots i) : P.eval z ≠ 0 := by
    change (q.map GaussianRational.toComplex).eval z ≠ 0
    rw [hfac, eval_mul, eval_C, eval_prod]
    apply mul_ne_zero hlead
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    simpa only [eval_sub, eval_X, eval_C, sub_ne_zero] using hz i
  have hcast := rationalSplitMoment_cast q right x γ hden precision samples degree moment
    (piPrecision + 2) (fun t ht => ⟨havoid' _ (fun i => (havoid i).1 t ht),
      havoid' _ (fun i => (havoid i).2.1 t ht), havoid' _ (fun i => by
        have h := (havoid i).2.2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have he : contourPoint T.third T.first (1 - t) = contourPoint T.first T.third t := by
          simp only [contourPoint, Complex.ofReal_sub, Complex.ofReal_one]
          ring
        rwa [he] at h)⟩)
  have hactual := T.powerMoment (neffSplitTriangle_area_pos right (x : ℝ) hR hγ)
    P roots lead hlead hfac havoid moment
  have hfilter : (univ.filter fun i => T.Inside (roots i)) =
      univ.filter fun i => splittingCone right (x : ℝ) (γ : ℝ) (roots i) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact neffSplitTriangle_inside_iff_cone right hx hrad hγ (hrootCap i) (hRay i)
  rw [hfilter] at hactual
  have hpanel := neffSplitIntegralPanels_error roots lead hlead hfac right hx hlow hband
    hhigh hbound hden precision samples degree moment hstep (hmid ▸ hmin) hcap hrootCap
      hroot hcenter
  have hpanel' :
      ‖T.integral (neffMomentIntegrand P moment) -
        neffSplitIntegralPanels P right (x : ℝ) (γ : ℝ) denominator precision samples
          degree moment‖ ≤
      (((Fintype.card ι : ℝ) * (cap + 8 * R) ^ moment /
        (2 * ((1 / 2 : ℝ) ^ precision / denominator))) * (1 / 2 : ℝ) ^ degree) * (6 * R) := by
    simpa only [T, R, hmid] using hpanel
  rw [norm_sub_rev] at hpanel'
  obtain ⟨hπerror, hπpos⟩ := rationalPiApproximation_dyadicError piPrecision
  dsimp only
  rw [hcast]
  exact norm_approximateContourMoment_sub_le hπpos.le hπerror hactual hpanel'

end PolynomialSystems
