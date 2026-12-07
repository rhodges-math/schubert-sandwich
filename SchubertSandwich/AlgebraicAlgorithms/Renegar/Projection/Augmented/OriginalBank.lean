import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.Run
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.OriginalChartWorker
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.PrefixBank
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Augmented.ProjectionDirectory

/-! # Pack the original projection polynomials in their exact ordinal order -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Wd (q : ℕ) := 2 ^ q * 2 ^ q

/-- Decode the original projection address, run its chart and read the requested coefficient or Gram
projection. -/
noncomputable def originalProjectionWorker (S : LayerSchedule)
    (q n b m d base scale size weight ordinal : ℕ) : LayerSchedule :=
  let chart := ordinal / (samplingProjectionAddressOrdinal m n d).size
  let T := augmentedChartRun S q n b m d base scale size weight chart
  let fields := readSamplingProjectionTest m n d ordinal
  let count := 2 ^ samplingTarskiAddressExponent n d
  let width := integerGridDeterminantWidth (base ^ (b + 1))
    (samplingOriginalGramSampleBits n b d scale size weight base)
  originalChartWorker T q b m base count width fields

/-- An original projection circuit has a polynomial-time directory from its ordinal and compact
chart data. -/
theorem originalProjectionWorker_directory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q n b m d base scale size weight ordinal momentBits : List Bool → ℕ}
    (hq : UnaryFn q) (hn : UnaryFn n) (hb : UnaryFn b) (hm : DirectoryNat m) (hd : DirectoryNat d)
    (hBase : DirectoryNat base) (ht : UnaryFn scale) (hL : UnaryFn size) (hW : DirectoryNat weight)
    (hi : DirectoryNat ordinal) (ha : UnaryFn momentBits) (hMoment : ∀ x, 6 * m x + 3 ≤ 2 ^
      momentBits x) :
    LayerDirectory (fun x => originalProjectionWorker (S x) (q x) (n x) (b x) (m x) (d x) (base x)
      (scale x) (size x) (weight x) (ordinal x)) := by
  let chart := hi.div (DirectoryNat.samplingProjectionAddressOrdinal_size hm hn hd)
  let T := augmentedChartRun_directory hS hq hn hb hm hd hBase ht hL hW chart ha hMoment
  let f := DirectoryNat.readSamplingProjectionTest_directory hm hn hd hi
  let count := DirectoryNat.twoPow (DirectoryNat.samplingTarskiAddressExponent_unary hn hd)
  let width := DirectoryNat.samplingOriginalGramWidth_field hn hb hd ht hL hW hBase
  exact originalChartWorker_directory T hq hb hm hBase count width f

/-- An original projection circuit consumes exactly the source literals. -/
theorem originalProjectionWorker_literalCount (S : LayerSchedule)
    (q n b m d base scale size weight ordinal : ℕ) :
    (originalProjectionWorker S q n b m d base scale size weight ordinal).literalCount
      = S.literalCount := by
  unfold originalProjectionWorker
  rw [originalChartWorker_literalCount]
  exact augmentedChartRun_literalCount _ _ _ _ _ _ _ _ _ _ _

/-- An original projection circuit returns one packed polynomial prefix. -/
theorem originalProjectionWorker_resultCount (S : LayerSchedule)
    (q n b m d base scale size weight ordinal : ℕ) :
    (originalProjectionWorker S q n b m d base scale size weight ordinal).resultCount = Wd q :=
  originalChartWorker_resultCount _ _ _ _ _ _ _ _

/-- At a valid ordinal the circuit selects the prescribed chart and its exact coefficient. -/
theorem originalProjectionWorker_at (S : LayerSchedule) {q n b m d base t L W : ℕ}
    (s : SamplingShape m n d) (a : SamplingProjectionAddress m n d) :
    let j := ((samplingProjectionOrdinal m n d).index (s, a)).val
    let chart := ((samplingShapeOrdinal m n d).index s).val
    let U := augmentedChartRun S q n b m d base t L W chart
    let count := 2 ^ samplingTarskiAddressExponent n d
    let width := integerGridDeterminantWidth (base ^ (b + 1))
      (samplingOriginalGramSampleBits n b d t L W base)
    originalProjectionWorker S q n b m d base t L W j =
      originalChartWorker U q b m base count width a.fields := by
  intro j chart U count width
  have hChart : j / (samplingProjectionAddressOrdinal m n d).size = chart :=
    FiniteOrdinal.prod_index_div_apply (samplingShapeOrdinal m n d)
      (samplingProjectionAddressOrdinal m n d) s a
  unfold originalProjectionWorker
  rw [hChart, readSamplingProjectionTest_index s a]

end RelativizedClasses
