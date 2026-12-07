import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedPreparedRows
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.DispatchOrdinalLayout
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.SturmSource
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Capacity.Directory

/-! # Take one augmented coefficient column from a chart's sparse moment bank -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Select a sparse query, prepare its symbolic rows, and return the requested column. -/
def augmentedSturmChartColumn (S : LayerSchedule)
    (q m n b d base cap width query address : ℕ) : LayerSchedule :=
  let count := sturmColumnPrefixCount cap
  let row := SturmRowPrefixLayout.packed q count 0
  let a := row.shifted (sturmPackedRowWidth q count)
  let ec := base ^ b
  let R := chartSturmInputRows S q base b count (chartMomentParameterOffset q m)
    (chartMomentSparseOffset q m n d query)
  let T := sturmPreparedRowsStage R q count ec width (sturmSiteOrdinalTags cap address) a row
  sturmSiteOrdinalSchedule T q count ec width cap address (sturmPreparedRowLayout q count a row)

private theorem sturmPreparedRowLayout_directory {q count : List Bool → ℕ}
    (hq : UnaryFn q) (hCount : DirectoryNat count) {a b : List Bool → SturmRowPrefixLayout}
    (ha : SturmRowPrefixLayout.Directory a) (hb : SturmRowPrefixLayout.Directory b)
    (i : Fin 7) :
    SturmRowPrefixLayout.Directory (fun x => sturmPreparedRowLayout (q x) (count x) (a x)
      (b x) i) := by
  let N := DirectoryNat.twoPow hq
  let size := (hCount.add (.constant 1)).mul (N.mul N)
  let off (j : ℕ) := (DirectoryNat.constant j).mul size
  fin_cases i
  · exact ha.shifted (off 6)
  · exact .packed hq hCount (off 5)
  · exact hb.shifted (off 6)
  · exact .packed hq hCount (off 4)
  · exact .packed hq hCount (off 3)
  · exact .packed hq hCount size
  · exact .packed hq hCount (.constant 0)

/-- A single chart projection column has a polynomial-time directory given the compact chart, query
and site addresses. -/
theorem augmentedSturmChartColumn_directory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q m n b d base cap width query address : List Bool → ℕ}
    (hq : UnaryFn q) (hm : DirectoryNat m) (hn : UnaryFn n) (hb : UnaryFn b) (hd : DirectoryNat d)
    (hBase : DirectoryNat base) (hCap : DirectoryNat cap) (hWidth : DirectoryNat width)
    (hQuery : DirectoryNat query) (hSite : DirectoryNat address) :
    LayerDirectory (fun x => augmentedSturmChartColumn (S x) (q x) (m x) (n x) (b x)
      (d x) (base x) (cap x) (width x) (query x) (address x)) := by
  let hc := DirectoryNat.sturmColumnPrefixCount_field hCap
  let N := DirectoryNat.twoPow hq
  let size := (hc.add (.constant 1)).mul (N.mul N)
  let row := SturmRowPrefixLayout.Directory.packed hq hc (.constant 0)
  let a := row.shifted size
  let ec := hBase.powUnary hb
  let tags := sturmSiteOrdinalTags_directory hCap hSite
  let R := chartSturmSparseInputRows_directory hS hq hn hb hm hd hBase hc hQuery
  let T := sturmPreparedRowsStage_directory R hq hc ec hWidth tags.root tags.derivative
    tags.repeated
    tags.squarefree tags.test tags.common tags.first tags.dividend tags.dividendZero a row
  exact sturmSiteOrdinalSchedule_directory T hq hc ec hWidth hCap hSite
    (sturmPreparedRowLayout_directory hq hc a row)

end RelativizedClasses
