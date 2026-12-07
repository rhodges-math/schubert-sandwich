import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Division
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.FractionDeterminant
import Mathlib.Basic.Real.Basic

/-! # Rational polynomial rows with a single coefficient-ring denominator -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

/-- A polynomial in the current variable with one shared denominator in the earlier variables. -/
structure SymbolicSturmRow (R : Type*) [CommRing R] where
  /-- The polynomial after clearing its common coefficient denominator. -/
  numerator : R[X]
  /-- The scalar denominator shared by the coefficients. -/
  denominator : R

namespace SymbolicSturmRow

variable {R K : Type*} [CommRing R] [Field K]

/-- Specialize the earlier variables and divide by the shared scalar. -/
noncomputable def specialize (f : R →+* K) (r : SymbolicSturmRow R) : K[X] :=
  C (f r.denominator)⁻¹ * r.numerator.map f

/-- The numerator evaluates to the row multiplied by its denominator. -/
theorem numerator_map (f : R →+* K) (r : SymbolicSturmRow R) (h : f r.denominator ≠ 0) :
    r.numerator.map f = C (f r.denominator) * r.specialize f := by
  rw [specialize, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h, C_1, one_mul]

/-- A scaled numerator determines the specialized polynomial. -/
theorem specialize_eq (f : R →+* K) (r : SymbolicSturmRow R) (p : K[X])
    (h : f r.denominator ≠ 0) (hn : r.numerator.map f = C (f r.denominator) * p) :
    r.specialize f = p := by
  rw [specialize, hn, ← mul_assoc, ← C_mul, inv_mul_cancel₀ h, C_1, one_mul]

/-- Denominator clearing preserves the degree at every valid specialization. -/
theorem numerator_degree (f : R →+* K) (r : SymbolicSturmRow R) (h : f r.denominator ≠ 0) :
    (r.numerator.map f).natDegree = (r.specialize f).natDegree := by
  rw [numerator_map f r h, natDegree_C_mul h]

/-- Denominator clearing preserves the vanishing test on the whole row. -/
theorem numerator_zero_iff (f : R →+* K) (r : SymbolicSturmRow R) (h : f r.denominator ≠ 0) :
    r.numerator.map f = 0 ↔ r.specialize f = 0 := by
  rw [numerator_map f r h, mul_eq_zero, C_eq_zero, or_iff_right h]

/-- A genuine polynomial uses denominator one. -/
def ofPolynomial (p : R[X]) : SymbolicSturmRow R := ⟨p, 1⟩

/-- Specializing a symbolic row with unit denominator is coefficientwise polynomial mapping. -/
@[simp] theorem specialize_ofPolynomial (f : R →+* K) (p : R[X]) :
    (ofPolynomial p).specialize f = p.map f := by
  simp only [specialize, ofPolynomial, map_one, inv_one, one_mul]

/-- Negating the row changes only the numerator. -/
noncomputable def neg (r : SymbolicSturmRow R) : SymbolicSturmRow R :=
  ⟨-r.numerator, r.denominator⟩

/-- Specialization commutes with negating a symbolic row. -/
@[simp] theorem specialize_neg (f : R →+* K) (r : SymbolicSturmRow R) :
    r.neg.specialize f = -r.specialize f := by
  simp only [specialize, neg, Polynomial.map_neg, mul_neg]

/-- Multiplication uses only products in the coefficient ring. -/
noncomputable def mul (r s : SymbolicSturmRow R) : SymbolicSturmRow R :=
  ⟨r.numerator * s.numerator, r.denominator * s.denominator⟩

/-- Specialization commutes with multiplying symbolic rows. -/
@[simp] theorem specialize_mul (f : R →+* K) (r s : SymbolicSturmRow R) :
    (r.mul s).specialize f = r.specialize f * s.specialize f := by
  simp only [specialize, mul, Polynomial.map_mul, map_mul, mul_inv_rev]
  ring

/-- Differentiation does not act on the earlier variables or the denominator. -/
noncomputable def derivative (r : SymbolicSturmRow R) : SymbolicSturmRow R :=
  ⟨r.numerator.derivative, r.denominator⟩

/-- Specialization commutes with the univariate derivative. -/
@[simp] theorem specialize_derivative (f : R →+* K) (r : SymbolicSturmRow R) :
    r.derivative.specialize f = (r.specialize f).derivative := by
  rw [specialize, specialize, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
    zero_add]
  rw [derivative, Polynomial.derivative_map]

/-- Multiply the tagged numerator coefficient by the denominator to obtain a polynomial sign
test. -/
def coefficientSign (r : SymbolicSturmRow R) (j : ℕ) : R :=
  r.numerator.coeff j * r.denominator

/-- The sign of a specialized rational coefficient is the sign of the polynomial test. -/
theorem sign_specialize_coeff (f : R →+* ℝ) (r : SymbolicSturmRow R) (j : ℕ)
    (h : f r.denominator ≠ 0) :
    SignType.sign ((r.specialize f).coeff j) = SignType.sign (f (r.coefficientSign j)) := by
  rw [specialize, coeff_C_mul, coeff_map, mul_comm, ← div_eq_mul_inv, sign_div_eq_sign_mul h,
    coefficientSign, map_mul f]

end SymbolicSturmRow

end PolynomialSystems
