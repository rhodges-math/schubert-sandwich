import SchubertSandwich.PolynomialSystems.Roadmaps.OrderedSturmExpressions
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.BigOperators

/-! # Coefficient programs for univariate polynomial calculations -/
namespace PolynomialSystems

open Polynomial Finset

/-- A degree-bounded polynomial represented by one program per coefficient. -/
abbrev CoefficientProgram (parameters degreeBound : ℕ) :=
  Fin (degreeBound + 1) → OrderedFieldExpr parameters

namespace CoefficientProgram

variable {n D : ℕ}

/-- Evaluate the polynomial by substituting the parameters into its coefficients. -/
noncomputable def polynomial {K : Type*} [Field K] [LinearOrder K]
    (p : CoefficientProgram n D) (x : Fin n → K) : Polynomial K :=
  ∑ i : Fin (D + 1), monomial i.val ((p i).eval x)

/-- The polynomial evaluation reads the selected coefficient program. -/
@[simp] theorem coeff_polynomial {K : Type*} [Field K] [LinearOrder K]
    (p : CoefficientProgram n D) (x : Fin n → K) (i : Fin (D + 1)) :
    (p.polynomial x).coeff i.val = (p i).eval x := by
  rw [polynomial, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    exact coeff_monomial_of_ne _ (fun he => h (Fin.ext he.symm))
  · simp

/-- The represented polynomial respects the declared degree bound. -/
theorem natDegree_polynomial_le {K : Type*} [Field K] [LinearOrder K]
    (p : CoefficientProgram n D) (x : Fin n → K) : (p.polynomial x).natDegree ≤ D := by
  unfold polynomial
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)

/-- Read a coefficient program, using the constant zero outside the degree cap. -/
def coefficientAt (p : CoefficientProgram n D) (i : ℕ) : OrderedFieldExpr n :=
  if h : i < D + 1 then p ⟨i, h⟩ else .constant 0

/-- The total coefficient read agrees with the evaluated polynomial. -/
@[simp] theorem coefficientAt_eval {K : Type*} [Field K] [LinearOrder K]
    (p : CoefficientProgram n D) (x : Fin n → K) (i : ℕ) :
    (p.coefficientAt i).eval x = (p.polynomial x).coeff i := by
  by_cases h : i < D + 1
  · simpa only [coefficientAt, dite_eq_left h] using (coeff_polynomial p x ⟨i, h⟩).symm
  · have hz : (p.polynomial x).coeff i = 0 := coeff_eq_zero_of_natDegree_lt
      ((p.natDegree_polynomial_le x).trans_lt (by omega))
    simp [coefficientAt, h, OrderedFieldExpr.eval, hz]

/-- Compare an evaluated coefficient program with a polynomial within its degree cap. -/
theorem polynomial_eq_of_coeff_eq {K : Type*} [Field K] [LinearOrder K]
    (p : CoefficientProgram n D) (x : Fin n → K) {q : Polynomial K} (hq : q.natDegree ≤ D)
    (he : ∀ i : Fin (D + 1), (p i).eval x = q.coeff i.val) : p.polynomial x = q := by
  ext i
  by_cases hi : i ≤ D
  · exact (coeff_polynomial p x ⟨i, Nat.lt_succ_of_le hi⟩).trans (he ⟨i, Nat.lt_succ_of_le hi⟩)
  · have hi' := lt_of_not_ge hi
    rw [coeff_eq_zero_of_natDegree_lt ((p.natDegree_polynomial_le x).trans_lt hi'),
      coeff_eq_zero_of_natDegree_lt (hq.trans_lt hi')]

private def selectAtMost (p : CoefficientProgram n D)
    (out : Fin (D + 1) → OrderedFieldExpr n) (otherwise : OrderedFieldExpr n) :
    ℕ → OrderedFieldExpr n
  | 0 => otherwise
  | j + 1 =>
    if h : j < D + 1 then
      .select .ne (p ⟨j, h⟩) (out ⟨j, h⟩) (selectAtMost p out otherwise j)
    else selectAtMost p out otherwise j

/-- Select an output indexed by the highest nonzero coefficient. The
separate output is used when the polynomial is zero. -/
def selectDegree (p : CoefficientProgram n D)
    (out : Fin (D + 1) → OrderedFieldExpr n) (otherwise : OrderedFieldExpr n) : OrderedFieldExpr n
      :=
  selectAtMost p out otherwise (D + 1)

private theorem selectAtMost_eval_zero {K : Type*} [Field K] [LinearOrder K]
    (p : CoefficientProgram n D) (x : Fin n → K) (out : Fin (D + 1) → OrderedFieldExpr n)
    (otherwise : OrderedFieldExpr n) (hp : p.polynomial x = 0) (j : ℕ) :
    (selectAtMost p out otherwise j).eval x = otherwise.eval x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases h : j < D + 1
    · have hzero : (p ⟨j, h⟩).eval x = 0 := by rw [← coeff_polynomial, hp, coeff_zero]
      simpa only [selectAtMost, dite_eq_left h, OrderedFieldExpr.eval,
        signTestInField, hzero, ne_eq, not_true_eq_false, ite_false] using ih
    · simpa only [selectAtMost, dite_eq_right h] using ih

private theorem selectAtMost_eval_ne_zero {K : Type*} [Field K] [LinearOrder K]
    (p : CoefficientProgram n D) (x : Fin n → K) (out : Fin (D + 1) → OrderedFieldExpr n)
    (otherwise : OrderedFieldExpr n) (hp : p.polynomial x ≠ 0) (j : ℕ)
    (hj : (p.polynomial x).natDegree < j) :
    (selectAtMost p out otherwise j).eval x =
      (out ⟨(p.polynomial x).natDegree, Nat.lt_succ_of_le (p.natDegree_polynomial_le x)⟩).eval
        x := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : j < D + 1
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | he
      · have hzero : (p ⟨j, h⟩).eval x = 0 := by
          rw [← coeff_polynomial]
          exact coeff_eq_zero_of_natDegree_lt hlt
        simpa only [selectAtMost, dite_eq_left h, OrderedFieldExpr.eval, signTestInField,
          hzero, ne_eq, not_true_eq_false, ite_false] using ih hlt
      · have htop : (p ⟨j, h⟩).eval x ≠ 0 := by
          rw [← coeff_polynomial]
          change (p.polynomial x).coeff j ≠ 0
          rw [← he, coeff_natDegree]
          exact leadingCoeff_ne_zero.mpr hp
        simp only [selectAtMost, dite_eq_left h, OrderedFieldExpr.eval, signTestInField,
          ite_eq_left htop]
        congr
        exact he.symm
    · have hj' : (p.polynomial x).natDegree < j :=
        (p.natDegree_polynomial_le x).trans_lt (by omega)
      simpa only [selectAtMost, dite_eq_right h] using ih hj'

/-- The default degree-selection output is used for zero. -/
theorem selectDegree_eval_zero {K : Type*} [Field K] [LinearOrder K]
    (p : CoefficientProgram n D) (x : Fin n → K) (out : Fin (D + 1) → OrderedFieldExpr n)
    (otherwise : OrderedFieldExpr n) (hp : p.polynomial x = 0) :
    (p.selectDegree out otherwise).eval x = otherwise.eval x :=
  selectAtMost_eval_zero p x out otherwise hp _

/-- With a nonzero input polynomial, degree selection returns the expression
at the highest nonzero coefficient. -/
theorem selectDegree_eval_ne_zero {K : Type*} [Field K] [LinearOrder K]
    (p : CoefficientProgram n D) (x : Fin n → K) (out : Fin (D + 1) → OrderedFieldExpr n)
    (otherwise : OrderedFieldExpr n) (hp : p.polynomial x ≠ 0) :
    (p.selectDegree out otherwise).eval x =
      (out ⟨(p.polynomial x).natDegree, Nat.lt_succ_of_le (p.natDegree_polynomial_le x)⟩).eval x :=
  selectAtMost_eval_ne_zero p x out otherwise hp _ (Nat.lt_succ_of_le (p.natDegree_polynomial_le x))

end CoefficientProgram

end PolynomialSystems
