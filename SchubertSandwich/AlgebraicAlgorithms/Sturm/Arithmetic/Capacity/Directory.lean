import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Capacity.Sampling
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Augmented.ProjectionDirectory

/-! # Compact parameter descriptions for the Sturm row and interpolation banks -/

namespace RelativizedClasses.DirectoryNat

open Complexity PolynomialSystems

/-- The degree cap determines the number of blocks in a packed Sturm column in polynomial time. -/
theorem sturmColumnPrefixCount_field {cap : List Bool → ℕ} (hc : DirectoryNat cap) :
    DirectoryNat (fun x => sturmColumnPrefixCount (cap x)) :=
  (constant 8).mul (hc.add (.constant 1))

/-- The degree cap determines the growth factor for a Sturm column in polynomial time. -/
theorem sturmColumnFrameScale_field {cap : List Bool → ℕ} (hc : DirectoryNat cap) :
    DirectoryNat (fun x => sturmColumnFrameScale (cap x)) :=
  (constant 8).mul (hc.add (.constant 2))

/-- The degree cap determines the reserved matrix order in polynomial time. -/
theorem sturmColumnOrderBudget_field {cap : List Bool → ℕ} (hc : DirectoryNat cap) :
    DirectoryNat (fun x => sturmColumnOrderBudget (cap x)) :=
  ((constant 2).mul hc).add (.constant 1)

/-- The degree cap and coefficient width determine the column weight bound in polynomial time. -/
theorem sturmColumnWeightBudget_field {cap W : List Bool → ℕ} (hc : DirectoryNat cap)
    (hW : DirectoryNat W) :
    DirectoryNat (fun x => sturmColumnWeightBudget (cap x) (W x)) :=
  (hW.add (.constant 1)).mul ((sturmColumnFrameScale_field hc).pow 18)

/-- The variable count, degree cap, coefficient width and radix determine the sample-height bound in
polynomial time. -/
theorem sturmColumnSampleBits_field {vars cap W base : List Bool → ℕ} (hv : UnaryFn vars)
    (hc : DirectoryNat cap) (hW : DirectoryNat W) (hb : DirectoryNat base) :
    DirectoryNat (fun x => sturmColumnSampleBits (vars x) (cap x) (W x) (base x)) :=
  sturmTaggedSampleBits_directory (sturmColumnOrderBudget_field hc) (sturmColumnWeightBudget_field
    hc hW)
    (hb.powUnary hv)

/-- The three unary sampling parameters determine the Sturm input weight bound in polynomial
time. -/
theorem samplingSturmInputWeight_field {t L W : List Bool → ℕ} (ht : UnaryFn t)
    (hL : UnaryFn L) (hW : DirectoryNat W) :
    DirectoryNat (fun x => samplingSturmInputWeight (t x) (L x) (W x)) := by
  let H := ((((UnaryFn.const 2).mul ht).add hL).add (.const 4)).mul (ht.add (.const 1))
  exact (hW.add (.constant 1)).mul (twoPow (((UnaryFn.const 65).mul H).add (.const 4)))

/-- Both physical lengths used by a chart's augmented circuits are computed
from the shape and degree words. -/
theorem samplingSturmColumnArithmeticFields {vars n d t L W base : List Bool → ℕ}
    (hv : UnaryFn vars) (hn : UnaryFn n) (hd : DirectoryNat d) (ht : UnaryFn t)
    (hL : UnaryFn L) (hW : DirectoryNat W) (hb : DirectoryNat base) :
    let cap := fun x => 2 ^ samplingTarskiAddressExponent (n x) (d x)
    let samples := fun x => sturmColumnSampleBits (vars x) (cap x)
      (samplingSturmInputWeight (t x) (L x) (W x)) (base x)
    DirectoryNat (fun x => sturmColumnPrefixCount (cap x)) ∧
      DirectoryNat samples ∧
      DirectoryNat (fun x => integerGridDeterminantWidth (base x ^ vars x) (samples x)) := by
  intro cap samples
  let hCap := twoPow (samplingTarskiAddressExponent_unary hn hd)
  let hSamples := sturmColumnSampleBits_field hv hCap (samplingSturmInputWeight_field ht hL hW) hb
  exact ⟨sturmColumnPrefixCount_field hCap, hSamples, sturmTaggedGridWidth_directory
    (hb.powUnary hv) hSamples⟩

end RelativizedClasses.DirectoryNat
