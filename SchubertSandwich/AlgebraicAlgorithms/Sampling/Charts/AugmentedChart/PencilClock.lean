import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.Packet
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.Resources
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.ProjectedChart.PortResources
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.DeterminantSize

/-! # A cubic clock for the chart interpolation port -/

namespace RelativizedClasses

open PolynomialSystems

private theorem outerPencilResultant_depth_le (S : LayerSchedule) (q n b base degree bits : ℕ) :
    (outerPencilResultantSchedule S q n b base degree bits).depth ≤ S.depth + 288 *
      (q + 1) ^ 3 := by
  let count := base ^ (n + 1 + (b + 2))
  let width := integerGridDeterminantWidth count bits
  let P := outerPencilBank S q n base (outerPurePencilGate q n base degree)
  let D := polynomialDeterminantSchedule q (base ^ n) count width
  have hD : D.depth ≤ 256 * (q + 1) ^ 3 := polynomialDeterminantSchedule_depth_le q _ count width
  have hP : P.depth = S.depth + (q * (2 * q + 9) + 2 * q + 13) := outerPencilBank_depth S q n base _
  have hExtra : q * (2 * q + 9) + 2 * q + 15 ≤ 32 * (q + 1) ^ 3 := by
    nlinarith [Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]
  change P.depth + (1 + (0 + (1 + D.depth))) ≤ _
  omega

private theorem projectionCoordinateWorker_depth_le (q n count base outer inner lift direction
    slot : ℕ) :
    (projectionCoordinateWorker q n count base outer inner lift direction slot).depth ≤ 96 *
      (q + 1) ^ 3 := by
  let D := radixDerivativeSchedule q count base (projectionCoordinateShift n base slot)
  let E := polynomialEvalFrame q
  have hD : D.depth = 3 + q * (2 * q + 9) := by
    change 0 + (1 + (productSchedule q).depth) + (1 + 0) = _
    rw [productSchedule_depth]
    omega
  have hE : E.depth = 3 + q * (2 + q * (2 * q + 9)) := by
    change 0 + (1 + (powerBank q).depth) = _
    rw [powerBank_depth]
    omega
  change D.depth + (1 + ((E.depth + (1 + (wordProductBank q q).depth)) +
    (1 + (wordSumSchedule q).depth))) ≤ _
  rw [hD, hE, wordProductBank_depth, wordSumSchedule_depth]
  nlinarith [Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]

private theorem projectedChartPort_depth_le (q coords count base order width : ℕ) :
    (projectedChartPort q coords count base order width).depth ≤ 192 * (q + 1) ^ 3 := by
  rw [projectedChartPort_depth]
  nlinarith [Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]

private theorem resultantChartParameterFrame_depth_le (S : LayerSchedule)
    (q n b base outer inner lift direction stride order width : ℕ) :
    (resultantChartParameterFrame S q n b base outer inner lift direction stride order
      width).depth ≤
      S.depth + 320 * (q + 1) ^ 3 := by
  let count := base ^ (n + 2 + (b + 2))
  let W := projectionCoordinateWorker q n count base outer inner lift direction 0
  let P := projectedChartPort q (n + 1) (base ^ (b + 1)) base order width
  have hW : W.depth ≤ 96 * (q + 1) ^ 3 :=
    projectionCoordinateWorker_depth_le q n count base outer inner lift direction 0
  have hP : P.depth ≤ 192 * (q + 1) ^ 3 :=
    projectedChartPort_depth_le q (n + 1) (base ^ (b + 1)) base order width
  have hPos : 0 < (q + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos _)
  change S.depth + (1 + W.depth) + (1 + P.depth) ≤ _
  omega

/-- The outer determinant, coordinate projections and Hasse normalization
form a single cubic-length extension to the retained stationarity schedule. -/
theorem augmentedChartPacket_depth_le (S : LayerSchedule)
    (q n b m d base bits outer inner lift direction order width sideBase : ℕ) :
    (augmentedChartPacket S q n b m d base bits outer inner lift direction order width
      sideBase).depth ≤
      S.depth + 640 * (q + 1) ^ 3 := by
  let count := base ^ (n + 2 + (b + 2))
  let degree := 2 * d * (1 + (n + 1))
  let detWidth := integerGridDeterminantWidth count bits
  let raw := outerPencilResultantSchedule (bitSource (projectedChartPrefix q)) q (n + 1) b
    base degree bits
  let T := resultantChartParameterFrame raw q n b base outer inner lift direction
    (parallelDivisionSchedule q detWidth).width order width
  have hRaw : raw.depth ≤ 288 * (q + 1) ^ 3 := by
    have h := outerPencilResultant_depth_le (bitSource (projectedChartPrefix q)) q (n + 1) b
      base degree bits
    change raw.depth ≤ 0 + 288 * (q + 1) ^ 3 at h
    simpa only [Nat.zero_add] using h
  have hT : T.depth ≤ raw.depth + 320 * (q + 1) ^ 3 :=
    resultantChartParameterFrame_depth_le raw q n b base outer inner lift direction
      (parallelDivisionSchedule q detWidth).width order width
  have hPos : 0 < (q + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos _)
  change S.depth + (1 + T.depth) + (1 + 0) ≤ _
  omega

end RelativizedClasses
