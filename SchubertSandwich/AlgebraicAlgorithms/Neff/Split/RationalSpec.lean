import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.RationalChoice

/-! # Soundness and completeness of the rational contour search -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial Classical ComplexConjugate

/-- Quantitative geometry certified by an accepted center and slope band. -/
structure NeffSplitGeometry {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    (p : ℂ[X]) (s : RationalNeffSplit) (cap clearance : ℝ) : Prop where
  /-- The center lies within the allowed horizontal range. -/
  center_limit : |(s.center : ℝ)| < cap
  /-- The center is separated from every complex root. -/
  center_clear : ∀ z : ℂ, p.eval z = 0 → clearance < ‖(↑(s.center : ℝ) : ℂ) - z‖
  /-- The two closed boundary slopes and the interval between them miss all roots. -/
  vacant : ∀ i, |(roots i).im| < (s.low (Fintype.card ι) : ℝ) *
      |(roots i).re - (s.center : ℝ)| ∨
    (s.high (Fintype.card ι) : ℝ) * |(roots i).re - (s.center : ℝ)| < |(roots i).im|
  /-- Each cone at the upper slope is small enough for logarithmic recursion. -/
  balanced : ∀ side, 24 * (univ.filter fun i =>
    splittingCone side (s.center : ℝ) (s.high (Fintype.card ι) : ℝ) (roots i)).card ≤
      23 * Fintype.card ι

/-- The coefficient and root encodings have the same degree. -/
theorem neffSplitDegree {ι : Type*} [Fintype ι] (roots : ι → ℂ) (p : ℚ[X])
    (hfac : (p.map (Rat.castHom ℝ)).map Complex.ofRealHom = ∏ i, (X - C (roots i))) :
    p.natDegree = Fintype.card ι := by
  rw [← natDegree_map_eq_of_injective (Rat.castHom ℝ).injective p,
    ← natDegree_map_eq_of_injective (f := Complex.ofRealHom) Complex.ofReal_injective
      (p.map (Rat.castHom ℝ)), hfac,
    natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (roots i)]
  simp

/-- The exact rational tests are equivalent to the geometric splitting certificate. -/
theorem rationalNeffSplitPass_spec {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    {p : ℚ[X]} {cap δ R : ℚ} (s : RationalNeffSplit)
    (hfac : (p.map (Rat.castHom ℝ)).map Complex.ofRealHom = ∏ i, (X - C (roots i)))
    (hsep : ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).Separable)
    (hδ : 0 < (δ : ℝ)) (hR : 2 * (cap : ℝ) < (R : ℝ)) (hn : 0 < Fintype.card ι)
    (hbound : ∀ i, |(roots i).re| ≤ (cap : ℝ))
    (hclear : ∀ z w : ℂ, ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).eval z = 0 →
      ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).eval w = 0 → z ≠ w → 3 * (δ : ℝ) < ‖z - w‖) :
    rationalNeffSplitPass p cap δ R s = true ↔
      NeffSplitGeometry roots ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom) s cap δ := by
  let P := (p.map (Rat.castHom ℝ)).map Complex.ofRealHom
  let q := p.map (algebraMap ℚ GaussianRational)
  have hdeg := neffSplitDegree roots p hfac
  have hq : q.map GaussianRational.toComplex = P := gaussianPolynomial_realCast p
  have hfac' : q.map GaussianRational.toComplex = C 1 * ∏ i, (X - C (roots i)) := by
    change P = ∏ i, (X - C (roots i)) at hfac
    rw [hq, hfac, map_one, one_mul]
  have hsep' : (q.map GaussianRational.toComplex).Separable := hq.symm ▸ hsep
  obtain ⟨hlo, hhi⟩ := s.band_order hn
  have heval (y : ℝ) : P.eval (y : ℂ) = (↑((p.map (Rat.castHom ℝ)).eval y) : ℂ) :=
    eval_map_apply Complex.ofRealHom y
  have hcenter : rationalCenterClear p s.center δ = true ↔
      ∀ z : ℂ, P.eval z = 0 → (δ : ℝ) < ‖(↑(s.center : ℝ) : ℂ) - z‖ := by
    rw [rationalCenterClear_spec p hδ hsep]
    constructor
    · intro h z hz
      exact neffComplexClearance_of_realClear hδ hclear h hz
    · intro h y hy
      have hz : P.eval (y : ℂ) = 0 := by rw [heval, hy, Complex.ofReal_zero]
      simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h (y : ℂ) hz
  have hlimit : |s.center| < cap ↔ |(s.center : ℝ)| < (cap : ℝ) := by
    rw [← Rat.cast_abs, Rat.cast_lt]
  simp only [rationalNeffSplitPass, Bool.and_eq_true, decide_eq_true_eq, hcenter, hlimit, hdeg]
  constructor
  · rintro ⟨hc, hz, hb⟩
    obtain ⟨hv, hcount⟩ := (rationalSplitBandPass_spec roots 1 one_ne_zero hfac' hsep'
      hc.le hR hlo hhi hbound).mp hb
    exact ⟨hc, hz, hv, hcount⟩
  · intro h
    exact ⟨h.center_limit, h.center_clear,
      (rationalSplitBandPass_spec roots 1 one_ne_zero hfac' hsep'
        h.center_limit.le hR hlo hhi hbound).mpr ⟨h.vacant, h.balanced⟩⟩

/-- A passing output from the rational list satisfies the quantitative geometry. -/
theorem chooseRationalNeffSplit_spec {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    {p : ℚ[X]} {first last : ℤ} {cap δ R : ℚ} {s : RationalNeffSplit}
    (hfac : (p.map (Rat.castHom ℝ)).map Complex.ofRealHom = ∏ i, (X - C (roots i)))
    (hsep : ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).Separable)
    (hδ : 0 < (δ : ℝ)) (hR : 2 * (cap : ℝ) < (R : ℝ)) (hn : 0 < Fintype.card ι)
    (hbound : ∀ i, |(roots i).re| ≤ (cap : ℝ))
    (hclear : ∀ z w : ℂ, ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).eval z = 0 →
      ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).eval w = 0 → z ≠ w → 3 * (δ : ℝ) < ‖z - w‖)
    (hs : chooseRationalNeffSplit p first last cap δ R = some s) :
    s.band < 2 * Fintype.card ι + 1 ∧
      NeffSplitGeometry roots ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom) s cap δ := by
  have htested := List.find?_some hs
  have hmem := List.mem_of_find?_eq_some hs
  change s ∈ rationalNeffSplitOptions p first last cap δ at hmem
  obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hmem
  obtain ⟨j, hj, he⟩ := List.mem_map.mp hx
  rw [← he, ← neffSplitDegree roots p hfac]
  exact ⟨List.mem_range.mp hj,
    (rationalNeffSplitPass_spec roots ⟨x, j⟩ hfac hsep hδ hR hn hbound hclear).mp
      (he.symm ▸ htested)⟩

end PolynomialSystems
