import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.CompositionChart
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.ParamPorts

/-! # Exact chart, input atoms and raw root parameter from one stationarity prefix -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev BasePolynomial (b : ℕ) := MvPolynomial (Fin b) ℤ

/-- All three ports use the same determinant, so the raw root parameter stays aligned with its
chart. -/
theorem outerPencilChartWithParameter_contents
    {q n b base degree sampleBits outer inner lift order width coefficientWidth : ℕ}
    (hq : 0 < q) (hBase : 1 < base) (hOrder : base ^ (n + 1) + 1 ≤ 2 ^ q)
    (hTruncation : affineResultantDegree (n + 1) (degree - 1) < base)
    (hCount : base ^ (n + 2 + (b + 2)) + 1 ≤ 2 ^ q)
    (ho : outer < base) (hi : inner < base) (hl : lift < base)
    (p : MvPolynomial (Fin (n + 1)) (Polynomial (BasePolynomial b)))
    (hFlat : (flattenStationarity (n + 1) b p).totalDegree < base) (hp : p.totalDegree < base)
    (hDegree : degree < base) (hFit : OuterPencilResultantBounds base degree sampleBits p)
    (S : LayerSchedule) (input : Fin S.literalCount → Bool) (sideBase extra : ℕ)
    (hRead : ∀ pos : Fin (projectedChartPrefix q), S.contents input S.depth pos.val =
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
    (hCapacity : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q) :
    let count := base ^ (n + 2 + (b + 2))
    let detWidth := integerGridDeterminantWidth count sampleBits
    let C := outerPencilChartWithParameter S q n b base degree sampleBits
      outer inner lift direction order width sideBase extra
    let R := projectedGradientCoefficient p (negativePurePowers degree) (degree - 1) outer
      inner lift
    let words := (n + 1) * projectedChartPrefix q
    fixedScaleDivisionCapacity (detWidth + 1) detWidth < 2 ^ q →
    (∀ (slot : Option (Fin n)) (e bit : Fin (2 ^ q)),
      C.contents input C.depth (projectedChartPortAddress (liftCoordinateEquiv n slot) e bit).val =
        polynomialPrefixBits (radixWordPolynomial (q := q) base
          (flattenUnivariate b (projectedChart R direction order slot))) (polynomialPrefixAddress
            e bit)) ∧
    (∀ i : Fin extra, C.contents input C.depth (words + i.val) = S.contents input S.depth
      (sideBase + i.val)) ∧
    (∀ pos : Fin (projectedChartPrefix q), C.contents input C.depth (words + extra + pos.val) =
      polynomialPrefixBits (radixWordPolynomial (q := q) base
        (flattenUnivariate b (projectedChartSource R direction none))) pos) := by
  intro count detWidth C R words hDetWidth
  let source := bitSource (projectedChartPrefix q)
  let args (i : Fin source.literalCount) := S.contents input S.depth i.val
  let P := symbolicResultant (gradientPencil p (negativePurePowers degree)) (degree - 1)
  let raw := outerPencilResultantSchedule source q (n + 1) b base degree sampleBits
  let stride := (parallelDivisionSchedule q detWidth).width
  have hInitial (pos : Fin (projectedChartPrefix q)) :
      source.contents args source.depth pos.val =
        polynomialPrefixBits (radixWordPolynomial (q := q) base (flattenStationarity
          (n + 1) b p)) pos :=
    (bitSource_contents args pos).trans (hRead pos)
  have hStationary (a j : Fin (2 ^ q)) :
      source.contents args source.depth (a.val * 2 ^ q + j.val) =
        modularBit ((radixWordPolynomial (q := q) base (flattenStationarity (n + 1) b p)).coeff
          a.val) j := by
    have h := hInitial (polynomialPrefixAddress a j)
    rw [polynomialPrefixBits_at] at h
    exact h
  obtain ⟨hCore, hSaved, hParam⟩ := outerPencilChartWithParameter_ports S q n b base degree
    sampleBits
    outer inner lift direction order width sideBase extra input
  refine ⟨?_, hSaved, ?_⟩
  · intro slot e bit
    exact (hCore (projectedChartPortAddress (liftCoordinateEquiv n slot) e bit)).trans
      (outerPencilChartSchedule_contents hq hBase hOrder hTruncation hCount ho hi hl
        p hFlat hp hDegree hFit source args hInitial direction hPower hProjected hChart hCoeff
        hChartOrder hWidth hCapacity slot e bit hDetWidth)
  · intro pos
    exact (hParam pos).trans
      (resultantChartParameterFrame_parameter hq hBase ho hi hl ((Nat.le_succ _).trans hCount)
        P hFit.resultant hProjected direction stride order width hPower raw args
        (fun e he bit => outerPencilResultantSchedule_coeff hq hBase hOrder hTruncation hCount
          p hFlat hp hDegree hFit source args hStationary e he bit hDetWidth)
        (hChart none) pos)

end RelativizedClasses
