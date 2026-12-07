import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.FractionContour

/-! # Every panel's rational starting point is on its certified root-free side -/

namespace PolynomialSystems

open Polynomial

/-- The integer fraction point has the same complex coordinate as the contour point. -/
theorem fractionContourPoint_cast (a b t : GaussianFraction) (u : ℚ)
    (h : t.value = algebraMap ℚ GaussianRational u) :
    (fractionContourPoint a b t).value.toComplex =
      contourPoint a.value.toComplex b.value.toComplex u := by
  rw [fractionContourPoint_value _ _ _ _ h, rationalPanelPoint_cast]

/-- Pull back the root-free side assertion to the exact rational panel evaluation. -/
theorem fractionContourPoint_nonzero {r : GaussianRational[X]} (a b t : GaussianFraction)
    (u : ℚ) (ht : t.value = algebraMap ℚ GaussianRational u)
    (hz : (r.map GaussianRational.toComplex).eval (contourPoint a.value.toComplex b.value.toComplex
      u) ≠ 0) :
    r.eval (fractionContourPoint a b t).value ≠ 0 := by
  intro e
  have h := Polynomial.eval_map_apply GaussianRational.toComplex (fractionContourPoint a b
    t).value (p := r)
  rw [fractionContourPoint_cast _ _ _ _ ht, e, map_zero] at h
  exact hz h

/-- The three readout guards follow from clearance along the three directed sides. -/
theorem fractionSplitMoment_panels_nonzero
    (r : GaussianRational[X]) (right : Bool) (center slope : GaussianFraction)
    (x slopeValue : ℚ)
    (hc : center.value = algebraMap ℚ GaussianRational x)
    (hs : slope.value = algebraMap ℚ GaussianRational slopeValue)
    {denominator : ℕ} (hden : 0 < denominator) (precision samples : ℕ)
    (havoid :
      let T := neffSplitTriangle right (x : ℝ)
        (neffGeometricRadius denominator precision samples) (slopeValue : ℝ)
      let p := r.map GaussianRational.toComplex
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        p.eval (contourPoint T.first T.second t) ≠ 0 ∧
          p.eval (contourPoint T.second T.third t) ≠ 0 ∧
          p.eval (contourPoint T.first T.third t) ≠ 0) :
    let R := fractionGeometricRadius denominator hden precision samples
    let left := fractionSplitVertex right (!right) center R slope
    let last := fractionSplitVertex right right center R slope
    let ray := fractionRayParameter denominator hden precision samples
    let vertical := fun i : ℕ => GaussianFraction.realQuotient i 16 (by decide)
    (∀ j < samples + 1, r.eval (fractionContourPoint center left (ray j)).value ≠ 0) ∧
      (∀ j < 16, r.eval (fractionContourPoint left last (vertical j)).value ≠ 0) ∧
      (∀ j < samples + 1, r.eval (fractionContourPoint center last (ray j)).value ≠ 0) := by
  intro R left last ray vertical
  let T := neffSplitTriangle right (x : ℝ)
    (neffGeometricRadius denominator precision samples) (slopeValue : ℝ)
  have center_eq : center.value.toComplex = T.first := by
    rw [hc]
    apply Complex.ext <;> simp [T, neffSplitTriangle]
  have vertex (upper : Bool) :
      (fractionSplitVertex right upper center R slope).value.toComplex =
        (↑(x : ℝ) : ℂ) + (↑(neffGeometricRadius denominator precision samples) : ℂ) *
          neffSplitDirection right upper (slopeValue : ℝ) := by
    rw [fractionSplitVertex_value _ _ _ _ _ _ _ _ hc
      (fractionGeometricRadius_value denominator hden precision samples) hs,
      rationalSplitVertex_cast, rationalGeometricRadius_cast]
  have left_eq : left.value.toComplex = T.second := vertex (!right)
  have last_eq : last.value.toComplex = T.third := vertex right
  obtain ⟨_, _, rayRange, _⟩ := neffRayParameter_spec hden precision samples
  obtain ⟨_, _, vertRange, _⟩ := uniformContourParameter_spec (by decide : 0 < 16)
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    let u := rationalRayParameter denominator precision samples j
    apply fractionContourPoint_nonzero center left (ray j) u
      (fractionRayParameter_value denominator hden precision samples j)
    rw [center_eq, left_eq, show (u : ℝ) = neffRayParameter denominator precision samples j from
      rationalRayParameter_cast denominator precision samples j]
    exact (havoid _ (rayRange j hj.le)).1
  · intro j hj
    let u := rationalUniformParameter 16 j
    apply fractionContourPoint_nonzero left last (vertical j) u
      (GaussianFraction.realQuotient_value j 16 (by decide))
    rw [left_eq, last_eq, show (u : ℝ) = uniformContourParameter 16 j from
      rationalUniformParameter_cast 16 j]
    exact (havoid _ (vertRange j hj.le)).2.1
  · intro j hj
    let u := rationalRayParameter denominator precision samples j
    apply fractionContourPoint_nonzero center last (ray j) u
      (fractionRayParameter_value denominator hden precision samples j)
    rw [center_eq, last_eq, show (u : ℝ) = neffRayParameter denominator precision samples j from
      rationalRayParameter_cast denominator precision samples j]
    exact (havoid _ (rayRange j hj.le)).2.2

end PolynomialSystems
