import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.CircuitChart
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.CircuitDirectory
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.OrdinalDirectory

/-! # Use the exact chart dimensions in the quantifier directory -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The circuit folding usable chart rows into a quantified truth value has a polynomial-time
directory. -/
theorem samplingTruthFoldCircuit_directory {source : List Bool → LayerSchedule} (hSource
    : LayerDirectory source)
    {q m n d capacity rows truths : List Bool → ℕ} (hq : UnaryFn q)
    (hm : DirectoryNat m) (hn : UnaryFn n) (hd : DirectoryNat d) (hk : DirectoryNat capacity)
    (hr : DirectoryNat rows) (ht : DirectoryNat truths)
    {universal : List Bool → Bool} (hu : FPPred (fun x => universal x = true)) :
    LayerDirectory (fun x => chartTruthFoldCircuit (source x) (q x)
      (samplingTruthFoldRowCount (m x) (n x) (d x) (capacity x)) (rows x)
      (samplingTruthFoldStride (m x) (n x) (d x)) (samplingTruthFoldDenominatorBit (n x) (d x))
      (truths x) (universal x)) := by
  let hCount := (DirectoryNat.samplingShapeOrdinal_size hm hn hd).mul hk
  let orders := (DirectoryNat.sampleFactorBound_field hn hd).add (.constant 1)
  let tests := orders.add (hm.add (.constant 2))
  let width := (DirectoryNat.constant 1).add ((DirectoryNat.constant 2).mul tests)
  let denominator := (DirectoryNat.constant 2).add
    ((DirectoryNat.constant 2).mul (orders.add (.constant 1)))
  exact chartTruthFoldCircuit_directory hSource hq hCount hr width denominator ht hu

end RelativizedClasses
