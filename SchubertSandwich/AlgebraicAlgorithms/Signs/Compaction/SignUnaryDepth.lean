import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignCompressionSize
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.UnaryDepth
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignGatherSize
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Construction.TableCompression

/-! # The sign compression depth fits a unary word on compact requests -/

namespace RelativizedClasses

open Complexity

private theorem denseCharacteristicDepth_unary {q m : List Bool → ℕ} (hq : UnaryFn q) :
    UnaryFn (fun x => (PolynomialSystems.Berkowitz.berkowitzDenseCoefficients (q x)
      (m x)).depth) := by
  let one := UnaryFn.const 1
  let two := UnaryFn.const 2
  let factor := (UnaryFn.const 6).add (two.mul (hq.mul ((two.mul hq).add (UnaryFn.const 9))))
  let sub := (two.mul hq).add (UnaryFn.const 10)
  let left := one.add ((hq.add one).mul factor)
  let right := one.add (hq.mul factor)
  refine ((left.add (one.add sub)).add right |>.add one).of_eq fun x => ?_
  let F := 6 + 2 * (q x * (2 * q x + 9))
  change 1 + (q x + 1) * F + (1 + (2 * q x + 10)) + (1 + q x * F) + 1 =
    0 + (1 + (matrixProductBank (q x) (q x + 1)).depth) + (1 + (wordSubtractSchedule (q x)).depth) +
      (1 + (matrixProductBank (q x) (q x)).depth) + (1 + 0)
  rw [matrixProductBank_depth, matrixProductBank_depth,
    PolynomialSystems.Berkowitz.wordSubtractSchedule_depth, Nat.zero_add, Nat.add_zero]

/-- Compute the Cramer flag depth in unary from the word exponent and compact matrix dimension. -/
theorem signCramerDepth_unary {q m : List Bool → ℕ} (hq : UnaryFn q) (hm : DirectoryNat m) :
    UnaryFn (fun x => (signCramerFlags (q x) (m x)).depth) :=
  ((PolynomialSystems.Berkowitz.berkowitzDeterminantDepth_unary hq hm).add hq |>.add
    (UnaryFn.const 3)).of_eq
    (fun x => (signCramerFlags_depth (q x) (m x)).symm)

/-- Compute the depth of the rank-increasing row tests in unary from the word exponent. -/
theorem signRetainedRowsDepth_unary {q m : List Bool → ℕ} (hq : UnaryFn q) :
    UnaryFn (fun x => (signRetainedRows (q x) (m x)).depth) := by
  let two := UnaryFn.const 2
  let mult := (UnaryFn.const 5).add (two.mul (hq.mul ((two.mul hq).add (UnaryFn.const 9))))
  let degree := (two.mul hq).add (UnaryFn.const 6)
  let dense : UnaryFn (fun x => (PolynomialSystems.Berkowitz.berkowitzDenseCoefficients (q x)
    (m x)).depth) :=
    denseCharacteristicDepth_unary hq
  refine (((mult.add dense).add degree).add (UnaryFn.const 4) |>.add hq
    |>.add (UnaryFn.const 4)).of_eq fun x => ?_
  rw [signRetainedRows_depth, signPrefixRankMasks_depth, flatMatrixProduct_depth,
    parallelDegreeMask_depth]

/-- Compute the row flag depth in unary by combining the Cramer and prefix rank stages. -/
theorem signRowFlagsDepth_unary {q m : List Bool → ℕ} (hq : UnaryFn q) (hm : DirectoryNat m) :
    UnaryFn (fun x => (signRowFlags (q x) (m x)).depth) :=
  ((signCramerDepth_unary hq hm).add (signRetainedRowsDepth_unary (m := m) hq) |>.add
    (UnaryFn.const 2)).of_eq
    (fun x => (signRowFlags_depth (q x) (m x)).symm)

/-- The stable gather depth is unary-computable when the flag schedule depth and word exponent are
unary-computable. -/
theorem flaggedPayloadGatherDepth_unary {S : List Bool → LayerSchedule} {q width : List Bool → ℕ}
    (hS : UnaryFn (fun x => (S x).depth)) (hq : UnaryFn q) :
    UnaryFn (fun x => (flaggedPayloadGather (S x) (q x) (width x)).depth) := by
  let terms := hq.mul (((UnaryFn.const 2).mul hq).add (UnaryFn.const 9))
  exact ((((hS.add terms).add (hq.add (UnaryFn.const 1))).add hq).add (UnaryFn.const 8)).of_eq
    (fun x => (flaggedPayloadGather_depth (S x) (q x) (width x)).symm)

/-- Compute the depth of both stable gathers and their routing in unary from the word exponent and
matrix dimension. -/
theorem signTableCompressionDepth_unary {q m wp wq : List Bool → ℕ}
    (hq : UnaryFn q) (hm : DirectoryNat m) :
    UnaryFn (fun x => (signTableCompression (q x) (m x) (wp x) (wq x)).depth) := by
  let hp := flaggedPayloadGatherDepth_unary (S := fun x => signCramerFlags (q x) (m x))
    (width := wp) (signCramerDepth_unary hq hm) hq
  let hs := flaggedPayloadGatherDepth_unary (S := fun x => signRowFlags (q x) (m x))
    (width := wq) (signRowFlagsDepth_unary hq hm) hq
  exact (hp.add hs |>.add (UnaryFn.const 3)).of_eq
    (fun x => (signTableCompression_depth (q x) (m x) (wp x) (wq x)).symm)

end RelativizedClasses
