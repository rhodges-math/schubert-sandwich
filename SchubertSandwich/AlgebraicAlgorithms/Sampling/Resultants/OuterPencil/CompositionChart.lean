import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.CompositionRead
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.ChartLayout

/-! # The projected chart computed from one stationarity coefficient prefix -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial Complexity

private abbrev BasePolynomial (b : ℕ) := MvPolynomial (Fin b) ℤ

/-- The exact stationarity prefix yields the numerator and denominator of the projected chart. -/
theorem outerPencilChartSchedule_contents
    {q n b base degree sampleBits outer inner lift order width coefficientWidth : ℕ}
    (hq : 0 < q) (hBase : 1 < base) (hOrder : base ^ (n + 1) + 1 ≤ 2 ^ q)
    (hTruncation : affineResultantDegree (n + 1) (degree - 1) < base)
    (hCount : base ^ (n + 2 + (b + 2)) + 1 ≤ 2 ^ q)
    (ho : outer < base) (hi : inner < base) (hl : lift < base)
    (p : MvPolynomial (Fin (n + 1)) (Polynomial (BasePolynomial b)))
    (hFlat : (flattenStationarity (n + 1) b p).totalDegree < base) (hp : p.totalDegree < base)
    (hDegree : degree < base) (hFit : OuterPencilResultantBounds base degree sampleBits p)
    (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (hRead : ∀ pos : Fin (2 ^ q * 2 ^ q), S.contents input S.depth pos.val =
      polynomialPrefixBits (radixWordPolynomial (q := q) base (flattenStationarity
        (n + 1) b p)) pos)
    (direction : ℕ)
    (hPower : ∀ t : Fin (base ^ (n + 1)), momentProjectionExponent n base t.val < 2 ^ q)
    (hProjected : (projectedGradientCoefficient p (negativePurePowers degree) (degree - 1)
      outer inner lift).totalDegree < base)
    (hChart :
      let R := projectedGradientCoefficient p (negativePurePowers degree) (degree - 1)
        outer inner lift
      ∀ i, (flattenUnivariate b (projectedChartSource R direction i)).totalDegree < base)
    (hCoeff :
      let R := projectedGradientCoefficient p (negativePurePowers degree) (degree - 1)
        outer inner lift
      ∀ i d, ((radixPolynomial base (flattenUnivariate b (projectedChartSource R direction
        i))).coeff d).natAbs ≤
        2 ^ coefficientWidth)
    (hChartOrder : order + 1 < 2 ^ q) (hWidth : hasseOperandBound base (order + 1) coefficientWidth
      ≤ width)
    (hCapacity : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    (slot : Option (Fin n)) (e bit : Fin (2 ^ q)) :
    let count := base ^ (n + 2 + (b + 2))
    let detWidth := integerGridDeterminantWidth count sampleBits
    let C := outerPencilChartSchedule S q n b base degree sampleBits outer inner lift direction
      order width
    let R := projectedGradientCoefficient p (negativePurePowers degree) (degree - 1) outer
      inner lift
    fixedScaleDivisionCapacity (detWidth + 1) detWidth < 2 ^ q →
    C.contents input C.depth (projectedChartPortAddress (liftCoordinateEquiv n slot) e bit).val =
      polynomialPrefixBits (radixWordPolynomial (q := q) base
        (flattenUnivariate b (projectedChart R direction order slot))) (polynomialPrefixAddress
          e bit) := by
  intro count detWidth C R hDetWidth
  let P := symbolicResultant (gradientPencil p (negativePurePowers degree)) (degree - 1)
  let raw := outerPencilResultantSchedule S q (n + 1) b base degree sampleBits
  have hStationary (a j : Fin (2 ^ q)) :
      S.contents input S.depth (a.val * 2 ^ q + j.val) =
        modularBit ((radixWordPolynomial (q := q) base (flattenStationarity (n + 1) b p)).coeff
          a.val) j := by
    have h := hRead (polynomialPrefixAddress a j)
    rw [polynomialPrefixBits_at] at h
    exact h
  exact resultantChartFromBank_contents hq hBase ho hi hl ((Nat.le_succ _).trans hCount) P
    hFit.resultant hProjected direction (parallelDivisionSchedule q detWidth).width hPower raw input
    (fun f hf j => outerPencilResultantSchedule_coeff hq hBase hOrder hTruncation hCount p
      hFlat hp hDegree
      hFit S input hStationary f hf j hDetWidth)
    hChart hCoeff hChartOrder hWidth hCapacity slot e bit

end RelativizedClasses
