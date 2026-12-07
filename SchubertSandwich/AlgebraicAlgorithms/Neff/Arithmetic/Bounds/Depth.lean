import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.ConvolutionSize
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Readout.WeightedPowerOutput
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.UnaryDepth
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ParallelDivisionSize

/-! # Unary depth of the shared polynomial arithmetic layers -/

namespace RelativizedClasses

open Complexity

/-- The balanced scalar multiplication's quadratic depth is unary-computable. -/
theorem productDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q) :
    UnaryFn (fun x => (productSchedule (q x)).depth) := by
  let c := UnaryFn.const
  exact ((c 1).add (hq.mul (((c 2).mul hq).add (c 9)))).of_eq
    fun x => (productSchedule_depth (q x)).symm

/-- The addition tree on each word row has polynomial unary depth. -/
theorem wordSumDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q) :
    UnaryFn (fun x => (wordSumSchedule (q x)).depth) := by
  let c := UnaryFn.const
  exact (hq.mul (((c 2).mul hq).add (c 9))).of_eq fun x => (wordSumSchedule_depth (q x)).symm

/-- Each level of a scalar product tree uses one multiplication and one rewire. -/
theorem wordProductBankDepth_unary {q t : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn t) :
    UnaryFn (fun x => (wordProductBank (q x) (t x)).depth) := by
  let c := UnaryFn.const
  exact (ht.mul ((c 2).add (hq.mul (((c 2).mul hq).add (c 9))))).of_eq
    fun x => (wordProductBank_depth (q x) (t x)).symm

/-- An independently described source adds its depth to the arithmetic product-sum stage. -/
theorem wordProductSumsDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q)
    {source : List Bool → LayerSchedule} (hs : UnaryFn (fun x => (source x).depth))
    (route : List Bool → ℕ → AddressedGate) :
    UnaryFn (fun x => (wordProductSums (source x) (q x) (route x)).depth) := by
  exact ((hs.add ((UnaryFn.const 1).add (wordProductBankDepth_unary hq hq))).add
    ((UnaryFn.const 1).add (wordSumDepth_unary hq)))

/-- Its degree changes the loaded factors, while a fixed bit size controls the arithmetic depth. -/
theorem weightedPowerSchedule_depth (q degree : ℕ) :
    (weightedPowerSchedule q degree).depth =
      5 + (gaussianPolynomialPower q q 0).depth + (wordProductBank q q).depth + (wordSumSchedule
        q).depth := by
  change ((0 + (1 + (0 + (1 + (gaussianPolynomialPower q q 0).depth)))) +
      (1 + (wordProductBank q q).depth) + (1 + (wordSumSchedule q).depth)) + (1 + 0) = _
  omega

/-- The homogeneous Gaussian power-sum's depth is cubic at any fixed degree parameter. -/
theorem weightedPowerDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q) (degree : List Bool → ℕ) :
    UnaryFn (fun x => (weightedPowerSchedule (q x) (degree x)).depth) := by
  let c := UnaryFn.const
  let U := hq.mul (((c 2).mul hq).add (c 9))
  let G := (c 1).add (hq.mul (((c 19).add ((c 2).mul hq)).add ((c 2).mul U)))
  have hG : UnaryFn (fun x => (gaussianPolynomialPower (q x) (q x) 0).depth) :=
    G.of_eq fun x => (gaussianPolynomialPower_depth (q x) (q x) 0).symm
  exact ((((c 5).add hG).add (wordProductBankDepth_unary hq hq)).add
    (wordSumDepth_unary hq)).of_eq fun x => (weightedPowerSchedule_depth (q x) (degree x)).symm

/-- The signed quotient uses the same number of layers at every signed magnitude bound. -/
theorem parallelDivisionDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q) (width : List Bool → ℕ) :
    UnaryFn (fun x => (parallelDivisionSchedule (q x) (width x)).depth) := by
  let c := UnaryFn.const
  exact ((c 59).add (hq.mul ((c 39).add (hq.mul ((c 15).add ((c 2).mul hq)))))).of_eq
    fun x => (parallelDivisionSchedule_depth (q x) (width x)).symm

end RelativizedClasses
