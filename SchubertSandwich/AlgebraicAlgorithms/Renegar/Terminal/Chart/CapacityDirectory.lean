import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.CapacityOutput
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.OrdinalDirectory

/-! # Compact fields for the final chart budgets -/

namespace PolynomialSystems

open Complexity RelativizedClasses

/-- Compute the number of free derivative tests from the current block parameters. -/
theorem RenegarBlockParameters.HasDirectory.freeChartTestCount {p : List Bool →
    RenegarBlockParameters}
    (hp : RenegarBlockParameters.HasDirectory p) : DirectoryNat (fun x =>
      (p x).freeChartTestCount) :=
  hp.1.mul (hp.2.1.add (.constant 1))

/-- Compute the derivative test weight exponent from the block's degree and coefficient height. -/
theorem RenegarBlockParameters.HasDirectory.freeChartWeight {p : List Bool → RenegarBlockParameters}
    (hp : RenegarBlockParameters.HasDirectory p) :
    DirectoryNat (fun x => PolynomialSystems.freeChartWeight (p x).weight (p x).degree) :=
  (hp.2.2.add (hp.2.1.mul (hp.2.1.add (.constant 1)))).add (.constant 1)

/-- Compute the free chart's stage-dependent size parameter in unary. -/
theorem freeChartShapeSize_unary {t : List Bool → ℕ} (ht : UnaryFn t) (stage : ℕ) :
    UnaryFn (fun x => freeChartShapeSize (t x) stage) :=
  (ht.pow_const (renegarAugmentedPower (stage + 1))).add (.const 2)

/-- Compute the padded root row count from the chart count and rows per chart. -/
theorem freeChartRootRows_field {m d : List Bool → ℕ} (hm : DirectoryNat m) (hd : DirectoryNat d) :
    DirectoryNat (fun x => freeChartRootRows (m x) (d x)) :=
  (DirectoryNat.samplingShapeOrdinal_size hm (.const 1) hd).mul
    ((DirectoryNat.constant 3).max (DirectoryNat.sampleFactorBound_field (.const 1) hd))

/-- Compute the binary output factor from the geometric scale. -/
theorem freeChartOutputFactor_field {shape : List Bool → RealQEShape}
    (ht : UnaryFn (fun x => renegarBlockScale (shape x))) (limit : ℕ) :
    DirectoryNat (fun x => freeChartOutputFactor limit (shape x)) :=
  DirectoryNat.twoPow (ht.pow_const (freeChartOutputPower limit))

end PolynomialSystems
