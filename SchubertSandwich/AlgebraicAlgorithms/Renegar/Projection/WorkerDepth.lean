import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.BlockBank
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.RunResource
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.ChartWorkerResource
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.ChartColumn.Depth

/-! # A common clock for the original and augmented projection columns -/

namespace RelativizedClasses

open PolynomialSystems

/-- An augmented column circuit adds at most a cubic depth in the word exponent to its source
schedule. -/
theorem augmentedProjectionColumnWorker_depth_le (S : LayerSchedule)
    (q n b m d base scale size weight ordinal : ℕ) :
    (augmentedProjectionColumnWorker S q n b m d base scale size weight ordinal).depth ≤
      S.depth + 5888 * (q + 1) ^ 3 := by
  change (augmentedProjectionColumn S q n b m d base scale size weight ordinal).depth ≤ _
  dsimp only [augmentedProjectionColumn]
  split
  · let chart := ordinal / (samplingProjectionAddressOrdinal m n d).size
    let T := augmentedChartRun S q n b m d base scale size weight chart
    let count := 2 ^ samplingTarskiAddressExponent n d
    let bits := integerGridDeterminantWidth (base ^ (b + 1))
      (samplingOriginalGramSampleBits n b d scale size weight base)
    have hT := augmentedChartRun_depth_le S q n b m d base scale size weight chart
    have h := originalChartWorker_depth_le T q b m base count bits (readSamplingProjectionTest
      m n d ordinal)
    change T.depth ≤ _ at hT
    change (originalChartWorker T q b m base count bits (readSamplingProjectionTest m n d
      ordinal)).depth ≤ _
    omega
  · let j := ordinal - (samplingProjectionOrdinal m n d).size
    let f := sparseProjectionFields m n d j
    let T := augmentedChartRun S q n b m d base scale size weight f.1
    let cap := 2 ^ samplingTarskiAddressExponent n d
    let width := integerGridDeterminantWidth (base ^ b)
      (sturmColumnSampleBits b cap (samplingSturmInputWeight scale size weight) base)
    have hT := augmentedChartRun_depth_le S q n b m d base scale size weight f.1
    have h := augmentedSturmChartColumn_depth_le T q m n b d base cap width f.2.1 f.2.2
    change T.depth ≤ _ at hT
    change (augmentedSturmChartColumn T q m n b d base cap width f.2.1 f.2.2).depth ≤ _
    omega

end RelativizedClasses
