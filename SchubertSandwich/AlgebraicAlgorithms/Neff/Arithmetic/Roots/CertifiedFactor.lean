import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.CertifiedMoment
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.Factor
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Roots.ConeFactors

/-! # The exact degree and coefficient accuracy of each rational child -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial Classical ComplexConjugate

/-- Count the roots assigned to the cone by the exact rational contour sign test. -/
noncomputable def NeffPanelBudget.coneDegree (b : NeffPanelBudget) (q : GaussianRational[X])
    (s : RationalNeffSplit) (side : Bool) : ℕ :=
  rationalSplitConeCount q side s.center (rationalGeometricRadius b.denominator b.startBits
    b.samples)
    (s.slope b.degree)

/-- The rule reconstructs the assigned factor at the common coefficient precision. -/
noncomputable def NeffPanelBudget.evaluateFactor (b : NeffPanelBudget) (p : ℚ[X])
    (s : RationalNeffSplit) (side : Bool) : ℚ[X] :=
  let q := p.map (algebraMap ℚ GaussianRational)
  let degree := b.coneDegree q s side
  roundPolynomialDyadic (rationalNeffFactor degree (b.evaluateMoment q s side)) b.roundPrecision

private theorem coneDegree_eq {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    (b : NeffPanelBudget) (hn : 0 < b.degree) (hdegree : b.degree = Fintype.card ι)
    {p : ℚ[X]} (hfac : (p.map (Rat.castHom ℝ)).map Complex.ofRealHom = ∏ i, (X - C (roots i)))
    (s : RationalNeffSplit) (hs : s.band < 2 * b.degree + 1) {cap : ℝ}
    (hgeom : NeffSplitGeometry roots ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom)
      s cap ((1 / 2 : ℝ) ^ b.clearanceBits))
    (hcapExp : cap ≤ (2 : ℝ) ^ b.radiusBits) (hbound : ∀ i, ‖roots i‖ ≤ cap) (side : Bool) :
    b.coneDegree (p.map (algebraMap ℚ GaussianRational)) s side =
      (univ.filter fun i => splittingCone side (s.center : ℝ) (s.slope b.degree : ℝ) (roots
        i)).card := by
  let q := p.map (algebraMap ℚ GaussianRational)
  have hq : q.map GaussianRational.toComplex = C 1 * ∏ i, (X - C (roots i)) := by
    rw [gaussianPolynomial_realCast, hfac, map_one, one_mul]
  obtain ⟨hR, _, _⟩ := b.radius_bounds hn hcapExp
  obtain ⟨hlow, hlt, _, _, _, _⟩ := b.slope_spec hn s hs
  have hmid : (s.slope b.degree : ℝ) = ((s.low b.degree : ℝ) + (s.high b.degree : ℝ)) / 2 := by
    unfold RationalNeffSplit.slope
    push_cast
    rfl
  have hγ : 0 ≤ (s.slope b.degree : ℝ) := by linarith
  have hlo : (s.low b.degree : ℝ) ≤ (s.slope b.degree : ℝ) := by linarith
  have hhi : (s.slope b.degree : ℝ) ≤ (s.high b.degree : ℝ) := by linarith
  have hz (i : ι) : |(roots i).im| ≠ (s.slope b.degree : ℝ) * |(roots i).re - (s.center : ℝ)| := by
    have h := hgeom.vacant i
    rw [← hdegree] at h
    exact h.elim
      (fun h => (h.trans_le (mul_le_mul_of_nonneg_right hlo (abs_nonneg _))).ne)
      (fun h => ((mul_le_mul_of_nonneg_right hhi (abs_nonneg _)).trans_lt h).ne')
  apply rationalSplitConeCount_eq roots 1 one_ne_zero hq side hgeom.center_limit.le _ hγ
    (fun i => (Complex.abs_re_le_norm _).trans (hbound i)) hz
  rw [rationalGeometricRadius_cast]
  have hpos : 0 < cap := (abs_nonneg (s.center : ℝ)).trans_lt hgeom.center_limit
  linarith

private theorem evaluateFactor_as_reconstruction {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    (b : NeffPanelBudget) (hn : 0 < b.degree) (hdegree : b.degree = Fintype.card ι)
    {p : ℚ[X]} (hfac : (p.map (Rat.castHom ℝ)).map Complex.ofRealHom = ∏ i, (X - C (roots i)))
    (s : RationalNeffSplit) (hs : s.band < 2 * b.degree + 1) {cap : ℝ}
    (hgeom : NeffSplitGeometry roots ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom)
      s cap ((1 / 2 : ℝ) ^ b.clearanceBits))
    (hcapExp : cap ≤ (2 : ℝ) ^ b.radiusBits) (hbound : ∀ i, ‖roots i‖ ≤ cap) (side : Bool) :
    let q := p.map (algebraMap ℚ GaussianRational)
    let S := {i : ι // splittingCone side (s.center : ℝ) (s.slope b.degree : ℝ) (roots i)}
    b.evaluateFactor p s side = roundPolynomialDyadic
      (rationalNeffFactor (Fintype.card S) (b.evaluateMoment q s side)) b.roundPrecision := by
  let q := p.map (algebraMap ℚ GaussianRational)
  let pred := fun i : ι => splittingCone side (s.center : ℝ) (s.slope b.degree : ℝ) (roots i)
  let N := Fintype.card {i : ι // pred i}
  change roundPolynomialDyadic (rationalNeffFactor (b.coneDegree q s side)
    (b.evaluateMoment q s side)) b.roundPrecision = _
  have hc : b.coneDegree q s side = (univ.filter pred).card :=
    coneDegree_eq roots b hn hdegree hfac s hs hgeom hcapExp hbound side
  have hcount : N = (univ.filter pred).card := Fintype.card_subtype pred
  rw [hc, ← hcount]

private theorem evaluateFactor_degree_spec {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    (b : NeffPanelBudget) (hn : 0 < b.degree) (hdegree : b.degree = Fintype.card ι)
    {p : ℚ[X]} (hfac : (p.map (Rat.castHom ℝ)).map Complex.ofRealHom = ∏ i, (X - C (roots i)))
    (s : RationalNeffSplit) (hs : s.band < 2 * b.degree + 1) {cap : ℝ}
    (hgeom : NeffSplitGeometry roots ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom)
      s cap ((1 / 2 : ℝ) ^ b.clearanceBits))
    (hcapExp : cap ≤ (2 : ℝ) ^ b.radiusBits) (hbound : ∀ i, ‖roots i‖ ≤ cap) (side : Bool) :
    let child := b.evaluateFactor p s side
    let region := univ.filter fun i => splittingCone side (s.center : ℝ) (s.slope b.degree : ℝ)
      (roots i)
    child.Monic ∧ child.natDegree = region.card ∧ 24 * child.natDegree ≤ 23 * b.degree := by
  let pred := fun i : ι => splittingCone side (s.center : ℝ) (s.slope b.degree : ℝ) (roots i)
  let region := univ.filter pred
  let N := Fintype.card {i : ι // pred i}
  let q := p.map (algebraMap ℚ GaussianRational)
  let moments := b.evaluateMoment q s side
  let child := b.evaluateFactor p s side
  have hr := evaluateFactor_as_reconstruction roots b hn hdegree hfac s hs hgeom hcapExp hbound side
  change child = roundPolynomialDyadic (rationalNeffFactor N moments) b.roundPrecision at hr
  have hcount : N = region.card := Fintype.card_subtype pred
  obtain ⟨hmonic, hdeg⟩ := rationalNeffFactor_monic_degree N moments b.roundPrecision
  obtain ⟨hlo, hband⟩ := s.band_order hn
  have hmid : (s.slope b.degree : ℝ) = ((s.low b.degree : ℝ) + (s.high b.degree : ℝ)) / 2 := by
    unfold RationalNeffSplit.slope
    push_cast
    rfl
  have hcone := splittingCone_midpoint_card_le roots side (s.center : ℝ) hlo hband
  rw [← hmid] at hcone
  have hb := hgeom.balanced side
  rw [← hdegree] at hb
  change child.Monic ∧ child.natDegree = region.card ∧ 24 * child.natDegree ≤ 23 * b.degree
  rw [hr]
  refine ⟨hmonic, hdeg.trans hcount, ?_⟩
  rw [hdeg, hcount]
  exact (Nat.mul_le_mul_left _ hcone).trans hb

/-- The approximation is monic of the exact enclosed degree, with the target
dyadic coefficient error on every coefficient. -/
theorem NeffPanelBudget.evaluateFactor_spec {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    (reflect : ι ≃ ι) (hconj : ∀ i, roots (reflect i) = conj (roots i))
    (b : NeffPanelBudget) (hn : 0 < b.degree) (hdegree : b.degree = Fintype.card ι)
    {p : ℚ[X]} (hfac : (p.map (Rat.castHom ℝ)).map Complex.ofRealHom = ∏ i, (X - C (roots i)))
    (s : RationalNeffSplit) (hs : s.band < 2 * b.degree + 1) {cap : ℝ}
    (hgeom : NeffSplitGeometry roots ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom)
      s cap ((1 / 2 : ℝ) ^ b.clearanceBits))
    (hcapExp : cap ≤ (2 : ℝ) ^ b.radiusBits) (hbound : ∀ i, ‖roots i‖ ≤ cap) (side : Bool) :
    let child := b.evaluateFactor p s side
    let region := univ.filter fun i => splittingCone side (s.center : ℝ) (s.slope b.degree : ℝ)
      (roots i)
    child.Monic ∧ child.natDegree = region.card ∧ 24 * child.natDegree ≤ 23 * b.degree ∧
      ∀ j, ‖((child.map (Rat.castHom ℝ)).map Complex.ofRealHom).coeff j -
        (∏ i ∈ region, (X - C (roots i))).coeff j‖ ≤ (1 / 2 : ℝ) ^ b.coefficientBits := by
  let q := p.map (algebraMap ℚ GaussianRational)
  let moments := b.evaluateMoment q s side
  let pred := fun i : ι => splittingCone side (s.center : ℝ) (s.slope b.degree : ℝ) (roots i)
  let region := univ.filter pred
  let S := {i : ι // pred i}
  let r := fun i : S => roots i.val
  let N := Fintype.card S
  let child := b.evaluateFactor p s side
  have hchild := evaluateFactor_as_reconstruction roots b hn hdegree hfac s hs hgeom hcapExp
    hbound side
  change child = roundPolynomialDyadic (rationalNeffFactor N moments) b.roundPrecision at hchild
  have hN : N ≤ b.degree := (Fintype.card_subtype_le pred).trans hdegree.ge
  have hp : (∏ i : S, (X - C (r i))) = ∏ i ∈ region, (X - C (roots i)) := by
    rw [Finset.prod_subtype (p := pred) _ (by simp [region])]
  have hr (j : ℕ) : ((∏ i : S, (X - C (r i))).coeff j).im = 0 := by
    rw [hp]
    exact coneRootProduct_coeff_im_zero roots reflect hconj side (s.center : ℝ) (s.slope
      b.degree : ℝ) j
  have hm (j : ℕ) (hj : j ≤ N) :=
    b.certifiedMoment roots hn hdegree hfac s hs hgeom hcapExp hbound side (hj.trans hN)
  obtain ⟨hmonic, hdeg, hbalance⟩ :=
    evaluateFactor_degree_spec roots b hn hdegree hfac s hs hgeom hcapExp hbound side
  change child.Monic ∧ child.natDegree = region.card ∧ _ ∧ _
  refine ⟨hmonic, hdeg, hbalance, fun j => ?_⟩
  change ‖((child.map (Rat.castHom ℝ)).map Complex.ofRealHom).coeff j -
    (∏ i ∈ region, (X - C (roots i))).coeff j‖ ≤ _
  rw [hchild]
  have he := rationalNeffFactor_coeff_error r moments b.roundPrecision (by positivity)
    (by positivity) (fun j _ hj => (hm j hj).1) (fun j _ hj => (hm j hj).2.1)
    (fun j _ hj => (hm j hj).2.2) hr j
  rw [← hp]
  exact he.trans (b.reconstruction_small hN)

end PolynomialSystems
