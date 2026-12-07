import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.Run
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.StationarityClock
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.PencilClock
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.ClockResource
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerClockResource

/-! # The complete chart construction has a uniform cubic clock -/

namespace RelativizedClasses

open PolynomialSystems Complexity

/-- Capture, stationarity, interpolation and the moment bank retain cubic
depth even on totalized compact parameter words. -/
theorem augmentedChartRun_depth_le (S : LayerSchedule)
    (q n b m d base scale size weight chart : ℕ) :
    (augmentedChartRun S q n b m d base scale size weight chart).depth ≤
      S.depth + 2048 * (q + 1) ^ 3 := by
  let f := readSamplingShapeFields n d chart
  let P := projectedChartPrefix q
  let rb := samplingStationarityRowBits n scale size weight
  let count := base ^ (n + 1 + b + 1)
  let sw := integerGridDeterminantWidth count (samplingStationaritySampleBits n b d rb base)
  let O := augmentedChartCapture S q m n d base chart
  let side := augmentedChartCaptureSide S q m n d base chart
  let active := augmentedChartSlotActive m n d chart
  let A := stationarityScheduleRetaining O q (n + 1) (n + 1) 1 base count sw side (m * P) active
  let bits := samplingOuterSampleBits n b d rb base
  let width := samplingChartHasseWidth n d base (samplingChartCoefficientBits scale size weight)
  let T := augmentedChartPacket A q n b m d base bits f.outerOrder f.innerOrder f.liftOrder
    f.direction f.chartOrder width P
  obtain ⟨_, _, hO, _⟩ := samplingObjectiveCapture_resource S q m n d base
    (augmentedChartSampleAddress m n d chart) (m * P) AddressedGate.copy
  change O.depth = S.depth + (4 * q + 26) at hO
  have hA : A.depth ≤ O.depth + 514 * (q + 1) ^ 3 :=
    stationarityScheduleRetaining_depth_le O q (n + 1) (n + 1) 1 base count sw side (m * P) active
  have hT : T.depth ≤ A.depth + 640 * (q + 1) ^ 3 :=
    augmentedChartPacket_depth_le A q n b m d base bits f.outerOrder f.innerOrder f.liftOrder
      f.direction f.chartOrder width P
  have hM := chartMomentBank_depth_le T q b m n d base
  have hCapture : 4 * q + 26 ≤ 32 * (q + 1) ^ 3 := by
    nlinarith [Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]
  change (chartMomentBank T q q b m n d base).depth ≤ _
  omega

end RelativizedClasses
