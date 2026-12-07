import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.AugmentedGuardedTarskiBank
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Augmented.ProjectionDirectory

/-! # A uniform directory for all sparse query words of a chart -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Compute a chart's sparse Tarski query count in polynomial time from the compact dimensions. -/
theorem DirectoryNat.augmentedSturmChartQueryCount_field {m n d : List Bool → ℕ}
    (hm : DirectoryNat m) (hn : UnaryFn n) (hd : DirectoryNat d) :
    DirectoryNat (fun x => augmentedSturmChartQueryCount (m x) (n x) (d x)) := by
  let D := DirectoryNat.sampleFactorBound_field hn hd
  have tests : DirectoryNat (fun x => sparseProjectionTestCount (m x) (n x) (d x)) :=
    ((D.add (.constant 1)).add (hm.add (.constant 2))).congr fun x =>
      (samplingSparseTestOrdinal_size (m x) (n x) (d x)).symm
  exact sparseSturmQueryCount_directory tests D

/-- The address exponent for the chart query bank is computable in unary. -/
theorem augmentedSturmChartQueryExponent_unary {m n d : List Bool → ℕ}
    (hm : DirectoryNat m) (hn : UnaryFn n) (hd : DirectoryNat d) :
    UnaryFn (fun x => augmentedSturmChartQueryExponent (m x) (n x) (d x)) :=
  (DirectoryNat.augmentedSturmChartQueryCount_field hm hn hd).size_unary

/-- Compute the projection-column address of a chart query in polynomial time. -/
theorem DirectoryNat.augmentedSturmChartStart_field {m n d chart query : List Bool → ℕ}
    (hm : DirectoryNat m) (hn : UnaryFn n) (hd : DirectoryNat d)
    (hChart : DirectoryNat chart) (hQuery : DirectoryNat query) :
    DirectoryNat (fun x => samplingAugmentedSturmStart (m x) (n x) (d x) (chart x) (query x)) := by
  let count := DirectoryNat.augmentedSturmChartQueryCount_field hm hn hd
  let N := DirectoryNat.twoPow (DirectoryNat.samplingTarskiAddressExponent_unary hn hd)
  let tail := (N.pow 3).mul (.constant 2)
  have sites : DirectoryNat (fun x => (sturmProjectionSiteOrdinal (2 ^
      samplingTarskiAddressExponent (n x) (d x))).size) :=
    (((N.pow 8).mul (.constant 2)).mul ((N.pow 2).mul ((DirectoryNat.constant 13).mul tail))).congr
      fun x => (sturmProjectionSiteOrdinal_size _).symm
  exact (DirectoryNat.samplingProjectionOrdinal_size hm hn hd).add
    (((hChart.mul count).add hQuery).mul sites)

/-- The padded bank of chart Tarski query words has a polynomial-time directory. -/
theorem augmentedSturmChartWordBankDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {m n d q t rowStart chart : List Bool → ℕ}
    (hm : DirectoryNat m) (hn : UnaryFn n) (hd : DirectoryNat d) (hq : UnaryFn q)
    (ht : UnaryFn t) (hBase : DirectoryNat rowStart) (hChart : DirectoryNat chart) :
    LayerDirectory (fun x => augmentedSturmChartWordBank (S x) (m x) (n x) (d x)
      (q x) (t x) (rowStart x) (chart x)) := by
  let e := fun x => samplingTarskiAddressExponent (n x) (d x)
  let start := fun x j => samplingAugmentedSturmStart (m x) (n x) (d x) (chart x) j
  have he : UnaryFn e := DirectoryNat.samplingTarskiAddressExponent_unary hn hd
  have hStart : SturmBitAddress start := fun hs hj =>
    DirectoryNat.augmentedSturmChartStart_field (hm.comp hs) (hn.comp hs) (hd.comp hs)
      (hChart.comp hs) hj
  have hRaw : LayerDirectory (fun x => augmentedSturmChartRawWordBank (S x) (m x) (n x) (d x)
      (q x) (t x) (rowStart x) (chart x)) :=
    guardedTarskiWordBankDirectory hS he hq ht hBase hStart
      (fun hs hj => sturmEndpointAddressColumns_indexed (he.comp hs) (hStart hs hj))
  let count := DirectoryNat.augmentedSturmChartQueryCount_field hm hn hd
  let width := DirectoryNat.twoPow hq
  exact hRaw.routeInto (LayerDirectory.source ((DirectoryNat.twoPow ht).mul width))
    (fun hs _ hw => .branch ((hw.div (width.comp hs)).lt (count.comp hs)) (.copy hw)
      (DirectoryGate.constant false))

end RelativizedClasses
