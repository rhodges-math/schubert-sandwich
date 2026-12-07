import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionEncoding
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.SumTensor

/-! # Two low-degree terms per output word of a Gaussian fraction operation -/

namespace RelativizedClasses

open PolynomialSystems Finset
open scoped BigOperators

/-- The operations preserve the unreduced integer numerator and denominator words. -/
inductive GaussianFractionOperation
  | add | mul | reciprocal

/-- An operand is one of the six input words or a literal scalar. -/
inductive FractionWordOperand
  | source (slot : ℕ)
  | zero
  | one
  | negOne

/-- Select the three factors for one product term in the real numerator, imaginary numerator or
denominator of a Gaussian fraction operation. -/
def GaussianFractionOperation.term (op : GaussianFractionOperation) (row term : ℕ) :
    FractionWordOperand × FractionWordOperand × FractionWordOperand :=
  if term < 2 then
    match op, row, term with
    | .add, 0, 0 => (.source 0, .source 5, .one)
    | .add, 0, 1 => (.source 3, .source 2, .one)
    | .add, 1, 0 => (.source 1, .source 5, .one)
    | .add, 1, 1 => (.source 4, .source 2, .one)
    | .add, 2, 0 => (.source 2, .source 5, .one)
    | .mul, 0, 0 => (.source 0, .source 3, .one)
    | .mul, 0, 1 => (.source 1, .source 4, .negOne)
    | .mul, 1, 0 => (.source 0, .source 4, .one)
    | .mul, 1, 1 => (.source 1, .source 3, .one)
    | .mul, 2, 0 => (.source 2, .source 5, .one)
    | .reciprocal, 0, 0 => (.source 0, .source 2, .one)
    | .reciprocal, 1, 0 => (.source 1, .source 2, .negOne)
    | .reciprocal, 2, 0 => (.source 0, .source 0, .one)
    | .reciprocal, 2, 1 => (.source 1, .source 1, .one)
    | _, _, _ => (.zero, .zero, .zero)
  else (.zero, .zero, .zero)

/-- Each designated output word is a sum with at most two terms, padded by zero terms. -/
def GaussianFractionOperation.factor (op : GaussianFractionOperation) (row term i : ℕ) :
    FractionWordOperand :=
  if i = 0 then (op.term row term).1
  else if i = 1 then (op.term row term).2.1
  else if i = 2 then (op.term row term).2.2
  else .one

/-- Number the real, imaginary, and denominator words of the two inputs. -/
def gaussianFractionInputWord (x y : GaussianFraction) : ℕ → ℤ
  | 0 => x.real
  | 1 => x.imag
  | 2 => x.denominator
  | 3 => y.real
  | 4 => y.imag
  | 5 => y.denominator
  | _ => 0

/-- Numerical meaning of a circuit operand. -/
def FractionWordOperand.value {R : Type*} [Ring R] (input : ℕ → R) : FractionWordOperand → R
  | .source slot => input slot
  | .zero => 0
  | .one => 1
  | .negOne => -1

private theorem factorProduct {R : Type*} [CommRing R] (input : ℕ → R)
    (op : GaussianFractionOperation) (row term : ℕ) {width : ℕ} (hwidth : 3 ≤ width) :
    (∏ j ∈ range width, (op.factor row term j).value input) =
      (op.term row term).1.value input *
        (op.term row term).2.1.value input * (op.term row term).2.2.value input := by
  have h := Finset.prod_subset (f := fun j => (op.factor row term j).value input)
    (Finset.range_subset_range.mpr hwidth)
    (fun j _ hj => by
      have h : 3 ≤ j := le_of_not_gt (fun h => hj (mem_range.mpr h))
      simp only [GaussianFractionOperation.factor, ite_eq_right (by omega : j ≠ 0),
        ite_eq_right (by omega : j ≠ 1), ite_eq_right (by omega : j ≠ 2),
        FractionWordOperand.value])
  rw [← h]
  norm_num [Finset.prod_range_succ, GaussianFractionOperation.factor, FractionWordOperand.value]

private theorem termSum {R : Type*} [CommRing R] (input : ℕ → R)
    (op : GaussianFractionOperation) (row : ℕ) {width : ℕ} (hwidth : 3 ≤ width) :
    (∑ term : Fin width, ∏ j ∈ range width, (op.factor row term.val j).value input) =
      ((op.term row 0).1.value input * (op.term row 0).2.1.value input * (op.term row
        0).2.2.value input) +
      ((op.term row 1).1.value input * (op.term row 1).2.1.value input * (op.term row 1).2.2.value
        input) := by
  let f := fun term => (op.term row term).1.value input *
    (op.term row term).2.1.value input * (op.term row term).2.2.value input
  simp only [factorProduct input op row _ hwidth]
  rw [Fin.sum_univ_eq_sum_range f]
  have h : (∑ i ∈ range 2, f i) = ∑ i ∈ range width, f i := by
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro j _ hj
    have hj' : 2 ≤ j := le_of_not_gt (fun h => hj (mem_range.mpr h))
    simp only [f, GaussianFractionOperation.term, ite_eq_right (not_lt.mpr hj'),
      FractionWordOperand.value,
      mul_zero]
  rw [← h]
  simp only [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.reduceAdd, f]

/-- The third word of a reciprocal is the squared norm of the numerator. -/
theorem GaussianFraction.squaredNumeratorNorm_natCast (x : GaussianFraction) :
    (x.squaredNumeratorNorm : ℤ) = x.real * x.real + x.imag * x.imag := by
  simp only [GaussianFraction.squaredNumeratorNorm, Nat.cast_add, pow_two, Int.natAbs_mul_self]

/-- All three word formulas are exact before reduction to the circuit's word base. -/
theorem fractionWordTerms_exact (op : GaussianFractionOperation) (x y : GaussianFraction)
    (hn : op = .reciprocal → 0 < x.squaredNumeratorNorm) {width : ℕ} (hw : 3 ≤ width)
      (row : Fin 3) :
    (∑ t : Fin width, ∏ j ∈ range width,
      (op.factor row.val t.val j).value (gaussianFractionInputWord x y)) =
      gaussianFractionInputWord
        (match op with | .add => x.add y | .mul => x.mul y | .reciprocal => x.inv) y row.val := by
  rw [termSum _ op row.val hw]
  fin_cases row <;> cases op <;>
    simp_all [GaussianFractionOperation.term, FractionWordOperand.value,
      gaussianFractionInputWord, GaussianFraction.add, GaussianFraction.mul, GaussianFraction.inv,
      GaussianFraction.squaredNumeratorNorm_natCast, sub_eq_add_neg]

end RelativizedClasses
