import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.MomentRead
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.ComposeParamRead
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.StationarityPencil

/-! # The resultant circuit supplies the chart packet used by the augmented tests -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev gradientDegree (n d : ℕ) := 2 * d * (1 + (n + 1))

/-- The chart circuit takes the logical sample's ordering data and retains its original atoms. -/
noncomputable abbrev augmentedChartPacket (S : LayerSchedule)
    (q n b m d base sampleBits outer inner lift direction order width sideBase : ℕ)
      : LayerSchedule :=
  outerPencilChartWithParameter S q n b base (gradientDegree n d) sampleBits
    outer inner lift direction order width sideBase (m * projectedChartPrefix q)

/-- All three physical ports belong to the same projected sampling shape. -/
theorem augmentedChartPacket_reads {q n b m d base sampleBits width coefficientWidth sideBase : ℕ}
    (hq : 0 < q) (hBase : 1 < base) (hOrder : base ^ (n + 1) + 1 ≤ 2 ^ q)
    (hTruncation : affineResultantDegree (n + 1) (sampleEquationDegree n d) < base)
    (hCount : base ^ (n + 2 + (b + 2)) + 1 ≤ 2 ^ q)
    (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ))
    (s : SamplingShape m n d)
    (ho : s.outerOrder.val < base) (hi : s.innerOrder.val < base) (hl : s.liftOrder.val < base)
    (hFlat : (flattenStationarity (n + 1) b (samplingPaddedStationarity g s)).totalDegree < base)
    (hp : (samplingPaddedStationarity g s).totalDegree < base)
    (hDegree : gradientDegree n d < base)
    (hFit : OuterPencilResultantBounds base (gradientDegree n d) sampleBits
      (samplingPaddedStationarity g s))
    (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (hRead : ∀ bit : Fin (projectedChartPrefix q), S.contents input S.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base (flattenStationarity (n + 1) b
        (samplingPaddedStationarity g s))) bit)
    (hAtoms : SamplingLiftCoefficientReader q (fun j => S.contents input S.depth (sideBase + j))
      (fun j => radixPolynomial base (flattenFiber n b (g j))))
    (hPower : ∀ t : Fin (base ^ (n + 1)), momentProjectionExponent n base t.val < 2 ^ q)
    (hProjected : (sampleResultantCoefficient g s).totalDegree < base)
    (hChart : ∀ i, (flattenUnivariate b (projectedChartSource (sampleResultantCoefficient g s)
      s.direction.val i)).totalDegree < base)
    (hCoeff : ∀ i k, ((radixPolynomial base (flattenUnivariate b
      (projectedChartSource (sampleResultantCoefficient g s) s.direction.val i))).coeff k).natAbs ≤
        2 ^ coefficientWidth)
    (hChartOrder : s.chartOrder.val + 1 < 2 ^ q)
    (hWidth : hasseOperandBound base (s.chartOrder.val + 1) coefficientWidth ≤ width)
    (hCapacity : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    (hDetWidth : let w := integerGridDeterminantWidth (base ^ (n + 2 + (b + 2))) sampleBits
      fixedScaleDivisionCapacity (w + 1) w < 2 ^ q) :
    let T := augmentedChartPacket S q n b m d base sampleBits s.outerOrder.val s.innerOrder.val
      s.liftOrder.val s.direction.val s.chartOrder.val width sideBase
    ChartMomentPacketReads q base (T.contents input T.depth) g s := by
  intro T
  rw [sampleResultantCoefficient_padded] at hProjected hChart hCoeff
  obtain ⟨hCoordinates, hSaved, hParameter⟩ := outerPencilChartWithParameter_contents
    hq hBase hOrder hTruncation hCount ho hi hl (samplingPaddedStationarity g s) hFlat hp
    hDegree hFit S input sideBase (m * projectedChartPrefix q) hRead s.direction.val hPower
    hProjected hChart hCoeff hChartOrder hWidth hCapacity hDetWidth
  constructor
  · intro slot bit
    obtain ⟨i, j, h⟩ := exists_block_address bit
    have he : bit = polynomialPrefixAddress i j := Fin.ext h
    rw [he, sampleChartCoordinates, sampleResultantCoefficient_padded]
    exact hCoordinates slot i j
  · intro a j i
    let bit : Fin (m * projectedChartPrefix q) :=
      ⟨a.val * projectedChartPrefix q + (polynomialPrefixAddress j i).val,
        block_address_lt a (polynomialPrefixAddress j i)⟩
    exact (hSaved bit).trans (hAtoms a j i)
  · intro bit
    rw [sampleParameterPolynomial, sampleResultantCoefficient_padded]
    exact hParameter bit

end RelativizedClasses
