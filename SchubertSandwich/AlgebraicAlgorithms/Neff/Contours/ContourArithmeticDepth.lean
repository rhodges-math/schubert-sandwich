import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.Depth
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TaylorShiftLoad
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.GeometricPowerSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionPowerSched
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.OneMinusSchedule

/-! # Unary descriptions of the exact contour arithmetic depths -/

namespace RelativizedClasses

open Complexity

/-- The word power's fixed-q iteration has polynomial unary depth. -/
theorem modularPowerDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q)
    (exponent : List Bool → ℕ) : UnaryFn (fun x => (powerSchedule (q x) (exponent x)
      (q x)).depth) := by
  let c := UnaryFn.const
  exact ((c 1).add (hq.mul ((c 2).add (hq.mul (((c 2).mul hq).add (c 9)))))).of_eq
    fun x => (powerSchedule_depth (q x) (exponent x) (q x)).symm

/-- The numerator bank and superscript denominator are independent depth phases. -/
theorem weightedRationalPowerDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q) (degree : List
    Bool → ℕ) :
    UnaryFn (fun x => (weightedRationalPower (q x) (degree x)).depth) := by
  let c := UnaryFn.const
  let hN := (c 0).add ((c 1).add (weightedPowerDepth_unary hq degree))
  let hD := (((c 0).add ((c 1).add (modularPowerDepth_unary hq degree))).add
    ((c 1).add (productDepth_unary hq)))
  exact (hN.add ((c 1).add hD)).add ((c 1).add (c 0))

/-- Taylor translation reads the same weighted arithmetic with one extra routing layer. -/
theorem taylorShiftDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q) (degree : List Bool → ℕ) :
    UnaryFn (fun x => (taylorShiftSchedule (q x) (degree x)).depth) :=
  (UnaryFn.const 0).add ((UnaryFn.const 1).add (weightedRationalPowerDepth_unary hq degree))

/-- Homogeneous composition shares the same depth with the Taylor schedule. -/
theorem homogeneousComposeDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q) (degree : List
    Bool → ℕ) :
    UnaryFn (fun x => (homogeneousComposeSchedule (q x) (degree x)).depth) :=
  (UnaryFn.const 0).add ((UnaryFn.const 1).add (weightedRationalPowerDepth_unary hq degree))

/-- An arithmetic operation on one record uses a constant number of routing and tensor phases. -/
theorem gaussianFractionDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q)
    (op : GaussianFractionOperation) :
    UnaryFn (fun x => (gaussianFractionSchedule (q x) op).depth) := by
  let S := fun x => gaussianFractionSource (q x)
  let route := fun x => wordProductFactorRoute (q x)
    (fun row term factor => fractionOperandGate (q x) (op.factor row term factor))
  have hS : UnaryFn (fun x => (S x).depth) := UnaryFn.const 0
  exact (wordProductSumsDepth_unary hq hS route).add ((UnaryFn.const 1).add (UnaryFn.const 0))

end RelativizedClasses
