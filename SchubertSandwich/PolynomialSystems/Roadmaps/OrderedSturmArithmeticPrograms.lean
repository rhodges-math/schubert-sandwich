import SchubertSandwich.PolynomialSystems.Roadmaps.OrderedSturmCoefficientPrograms
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! # Arithmetic operations on coefficient programs -/
namespace PolynomialSystems

open Polynomial Finset

namespace OrderedFieldExpr

variable {n : ℕ}

/-- Add finitely many expression values, in increasing index order. -/
def sumRange (f : ℕ → OrderedFieldExpr n) : ℕ → OrderedFieldExpr n
  | 0 => .constant 0
  | m + 1 => .add (sumRange f m) (f m)

/-- Evaluating a range sum gives the sum of the evaluated expressions. -/
@[simp] theorem eval_sumRange {K : Type*} [Field K] [LinearOrder K]
    (f : ℕ → OrderedFieldExpr n) (m : ℕ) (x : Fin n → K) :
    (sumRange f m).eval x = ∑ i ∈ range m, (f i).eval x := by
  induction m with
  | zero => simp [sumRange, eval]
  | succ m ih => rw [sumRange, eval, ih, Finset.sum_range_succ]

/-- Form a product of a finite tuple of expressions in index order. -/
def prodFin : {m : ℕ} → (Fin m → OrderedFieldExpr n) → OrderedFieldExpr n
  | 0, _ => .constant 1
  | m + 1, f => .mul (prodFin (f ∘ Fin.castSucc)) (f (Fin.last m))

/-- Evaluating a finite product gives the product of the evaluated expressions. -/
@[simp] theorem eval_prodFin {K : Type*} [Field K] [LinearOrder K]
    {m : ℕ} (f : Fin m → OrderedFieldExpr n) (x : Fin n → K) :
    (prodFin f).eval x = ∏ i, (f i).eval x := by
  induction m with
  | zero => simp [prodFin, eval]
  | succ m ih =>
    rw [prodFin, eval, ih, Fin.prod_univ_castSucc]
    rfl

/-- Form a fixed power of an expression. -/
def pow (e : OrderedFieldExpr n) : ℕ → OrderedFieldExpr n
  | 0 => .constant 1
  | m + 1 => .mul (pow e m) e

/-- Evaluating an expression power raises the evaluated value to the same power. -/
@[simp] theorem eval_pow {K : Type*} [Field K] [LinearOrder K]
    (e : OrderedFieldExpr n) (m : ℕ) (x : Fin n → K) : (e.pow m).eval x = (e.eval x) ^ m := by
  induction m with
  | zero => simp [pow, eval]
  | succ m ih => rw [pow, eval, ih, pow_succ]

end OrderedFieldExpr

namespace CoefficientProgram

variable {n D E : ℕ}

/-- A polynomial with a single nonzero coefficient given by an expression. -/
def monomialProgram (i : ℕ) (a : OrderedFieldExpr n) : CoefficientProgram n D :=
  fun j => if i = j.val then a else .constant 0

/-- A coefficient slot within the cap represents the corresponding monomial. -/
@[simp] theorem polynomial_monomialProgram {K : Type*} [Field K] [LinearOrder K]
    (i : ℕ) (hi : i ≤ D) (a : OrderedFieldExpr n) (x : Fin n → K) :
    (monomialProgram (D := D) i a).polynomial x = monomial i (a.eval x) := by
  apply polynomial_eq_of_coeff_eq _ _ ((natDegree_monomial_le _).trans hi)
  intro j
  simp only [monomialProgram, coeff_monomial]
  split_ifs <;> simp [OrderedFieldExpr.eval]

/-- Read a polynomial into a new coefficient cap. -/
def resize (p : CoefficientProgram n D) (cap : ℕ) : CoefficientProgram n cap :=
  fun i => p.coefficientAt i.val

/-- Changing the coefficient cap preserves the realized polynomial when the degree fits. -/
@[simp] theorem polynomial_resize {K : Type*} [Field K] [LinearOrder K]
    (p : CoefficientProgram n D) (x : Fin n → K) (cap : ℕ)
    (hcap : (p.polynomial x).natDegree ≤ cap) :
    (p.resize cap).polynomial x = p.polynomial x :=
  polynomial_eq_of_coeff_eq _ _ hcap (fun i => p.coefficientAt_eval x i.val)

/-- Negate a bounded polynomial by negating each coefficient. -/
def neg (p : CoefficientProgram n D) : CoefficientProgram n D :=
  fun i => .neg (p i)

/-- Evaluating coefficientwise negation negates the realized polynomial. -/
@[simp] theorem polynomial_neg {K : Type*} [Field K] [LinearOrder K]
    (p : CoefficientProgram n D) (x : Fin n → K) : p.neg.polynomial x = -(p.polynomial x) := by
  apply polynomial_eq_of_coeff_eq _ _ (by simpa using p.natDegree_polynomial_le x)
  intro i
  simp [neg, OrderedFieldExpr.eval]

/-- Add polynomials with a common coefficient cap. -/
def add (p q : CoefficientProgram n D) : CoefficientProgram n D :=
  fun i => .add (p i) (q i)

/-- Evaluating a sum of coefficient programs adds their realized polynomials. -/
@[simp] theorem polynomial_add {K : Type*} [Field K] [LinearOrder K]
    (p q : CoefficientProgram n D) (x : Fin n → K) :
    (p.add q).polynomial x = p.polynomial x + q.polynomial x := by
  apply polynomial_eq_of_coeff_eq _ _
    (natDegree_add_le_of_degree_le (p.natDegree_polynomial_le x) (q.natDegree_polynomial_le x))
  intro i
  simp [add, OrderedFieldExpr.eval]

/-- Multiply by the bounded convolution of the coefficient programs. -/
def mul (p : CoefficientProgram n D) (q : CoefficientProgram n E) : CoefficientProgram n (D + E) :=
  fun i => OrderedFieldExpr.sumRange
    (fun j => .mul (p.coefficientAt j) (q.coefficientAt (i.val - j))) (i.val + 1)

/-- The bounded coefficient convolution realizes polynomial multiplication. -/
@[simp] theorem polynomial_mul {K : Type*} [Field K] [LinearOrder K]
    (p : CoefficientProgram n D) (q : CoefficientProgram n E) (x : Fin n → K) :
    (p.mul q).polynomial x = p.polynomial x * q.polynomial x := by
  apply polynomial_eq_of_coeff_eq _ _
    (natDegree_mul_le_of_le (p.natDegree_polynomial_le x) (q.natDegree_polynomial_le x))
  intro i
  simp only [mul, OrderedFieldExpr.eval_sumRange, OrderedFieldExpr.eval, coefficientAt_eval,
    coeff_mul]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => (p.polynomial x).coeff j * (q.polynomial x).coeff k) i.val).symm

/-- Differentiate by shifting and multiplying the coefficient programs. -/
def derivative (p : CoefficientProgram n D) : CoefficientProgram n D :=
  fun i => .mul (p.coefficientAt (i.val + 1)) (.constant (i.val + 1 : ℤ))

/-- The derivative program realizes the derivative of the original polynomial. -/
@[simp] theorem polynomial_derivative {K : Type*} [Field K] [LinearOrder K]
    (p : CoefficientProgram n D) (x : Fin n → K) : p.derivative.polynomial x =
      (p.polynomial x).derivative := by
  apply polynomial_eq_of_coeff_eq _ _ ((natDegree_derivative_le _).trans
    ((Nat.sub_le _ _).trans (p.natDegree_polynomial_le x)))
  intro i
  simp [derivative, OrderedFieldExpr.eval, coeff_derivative]

end CoefficientProgram

end PolynomialSystems
