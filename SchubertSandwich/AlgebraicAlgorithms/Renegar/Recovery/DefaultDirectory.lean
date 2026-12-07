import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.Default

/-! # Compact addresses for all gates of the complete chart -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- An augmented chart recovery has a polynomial-time directory from its source, chart index and row
start. -/
theorem recoveryAugmentedChart_directory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {m n d rowStart chart : List Bool → ℕ} (hm : DirectoryNat m) (hn : UnaryFn n)
      (hd : DirectoryNat d)
    (hBase : DirectoryNat rowStart) (hChart : DirectoryNat chart) :
    LayerDirectory (fun x => recoveryAugmentedChart (S x) (m x) (n x) (d x) (rowStart x)
      (chart x)) := by
  let D := fun x => sampleFactorBound (n x) (d x)
  let slots := fun x => recoveryChartSlots (n x) (d x)
  let q := fun x => recoveryChartWordExponent (n x) (d x)
  let t := fun x => augmentedSturmChartQueryExponent (m x) (n x) (d x)
  let tests := fun x => sparseProjectionTestCount (m x) (n x) (d x)
  let c := fun x => (2 * tests x).size
  let levels := fun x => (tests x).size
  let stride := fun x => 2 ^ levels x * 2 + 1
  have hD : DirectoryNat D := DirectoryNat.sampleFactorBound_field hn hd
  have hs : DirectoryNat slots := (DirectoryNat.constant 3).max hD
  have hq : UnaryFn q := recoveryWordExponent_unary hs (DirectoryNat.ofUnary hs.size_unary)
  have ht : UnaryFn t := augmentedSturmChartQueryExponent_unary hm hn hd
  have hTests : DirectoryNat tests :=
    ((hD.add (.constant 1)).add (hm.add (.constant 2))).congr fun x =>
      (samplingSparseTestOrdinal_size (m x) (n x) (d x)).symm
  have hc : UnaryFn c := ((DirectoryNat.constant 2).mul hTests).size_unary
  have hl : UnaryFn levels := hTests.size_unary
  have hStride : DirectoryNat stride := ((DirectoryNat.twoPow hl).mul (.constant 2)).add
    (.constant 1)
  let F := fun x => augmentedSturmChartWordFrame (S x) (m x) (n x) (d x) (q x) (t x) (rowStart x)
    (chart x)
  have hF : LayerDirectory F := augmentedSturmChartWordFrameDirectory hS hm hn hd hq ht hBase hChart
  let root := fun x => recoveryVariableChartRoot (F x) (q x) (t x) (c x) (tests x) (D x)
    (levels x) (slots x) 0
  have hRoot : LayerDirectory root :=
    recoveryVariableChartRoot_directory (S := F) hF hq ht hc hl hTests hD hs (.constant 0)
  change LayerDirectory (fun x => recoveryChartOutput (root x) (q x) (slots x) (tests x)
    (stride x) 0)
  exact recoveryChartOutputDirectory (S := root) hRoot hq hs hTests hStride (.constant 0)

end RelativizedClasses
