import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Fraction.ProductBank
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! # One denominator for the whole dense Gaussian polynomial register -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

/-- Integer Gaussian numerators before dividing by their common scalar. -/
abbrev GaussianNumerator := QuadraticAlgebra ℤ (-1) 0

/-- Map the integer components to rational components. -/
def gaussianNumeratorEmbedding : GaussianNumerator →+* GaussianRational where
  toFun z := ⟨(z.re : ℚ), (z.im : ℚ)⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_one' := by
    apply QuadraticAlgebra.ext
    · change (↑(1 : ℤ) : ℚ) = 1
      norm_num
    · change (↑(0 : ℤ) : ℚ) = 0
      norm_num
  map_add' p q := by apply QuadraticAlgebra.ext <;> simp
  map_mul' p q := by apply QuadraticAlgebra.ext <;> simp

/-- The real component of the Gaussian numerator embedding is the cast of the integer real
component. -/
@[simp] theorem gaussianNumeratorEmbedding_re (z : GaussianNumerator) :
    (gaussianNumeratorEmbedding z).re = z.re := rfl

/-- The imaginary component of the Gaussian numerator embedding is the cast of the integer imaginary
component. -/
@[simp] theorem gaussianNumeratorEmbedding_im (z : GaussianNumerator) :
    (gaussianNumeratorEmbedding z).im = z.im := rfl

/-- A dense Gaussian polynomial with one positive integer denominator. -/
structure GaussianScaledPolynomial where
  /-- The polynomial with Gaussian integer coefficients. -/
  numerator : GaussianNumerator[X]
  /-- The common denominator of the coefficients. -/
  denominator : ℕ
  /-- The common denominator is nonzero. -/
  denominator_pos : 0 < denominator

namespace GaussianScaledPolynomial

/-- Interpret the register as a polynomial over the Gaussian rationals. -/
noncomputable def value (p : GaussianScaledPolynomial) : GaussianRational[X] :=
  C (algebraMap ℚ GaussianRational (1 / (p.denominator : ℚ))) *
    p.numerator.map gaussianNumeratorEmbedding

/-- Access a coefficient without recomputing its denominator. -/
noncomputable def readCoeff (p : GaussianScaledPolynomial) (i : ℕ) : GaussianFraction :=
  ⟨(p.numerator.coeff i).re, (p.numerator.coeff i).im, p.denominator, p.denominator_pos⟩

/-- The coefficient view and the polynomial view use the same words. -/
theorem coeff_value (p : GaussianScaledPolynomial) (i : ℕ) :
    p.value.coeff i = (p.readCoeff i).value := by
  rw [value, coeff_C_mul, coeff_map]
  apply QuadraticAlgebra.ext <;>
    simp only [GaussianFraction.value, readCoeff, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, gaussianNumeratorEmbedding_re,
      gaussianNumeratorEmbedding_im, mul_zero, zero_mul, add_zero, mul_one,
      div_eq_mul_inv, mul_comm]

/-- Constant Gaussian fractions occupy one coefficient. -/
noncomputable def constant (a : GaussianFraction) : GaussianScaledPolynomial :=
  ⟨C ⟨a.real, a.imag⟩, a.denominator, a.denominator_pos⟩

/-- The constant register represents the constant polynomial with the given Gaussian fraction
value. -/
@[simp] theorem value_constant (a : GaussianFraction) :
    (constant a).value = C a.value := by
  apply Polynomial.ext
  intro i
  rw [coeff_value, coeff_C]
  by_cases h : i = 0
  · subst i
    simp only [readCoeff, constant, coeff_C_zero, ite_true]
  · rw [ite_eq_right h]
    have hx : (constant a).numerator.coeff i = 0 := by
      change (C (⟨a.real, a.imag⟩ : GaussianNumerator)).coeff i = 0
      exact coeff_C_of_ne_zero h
    apply QuadraticAlgebra.ext <;> simp [GaussianFraction.value, readCoeff, hx]

/-- Add numerator arrays after clearing the other operand's denominator. -/
noncomputable def add (p q : GaussianScaledPolynomial) : GaussianScaledPolynomial :=
  ⟨C (q.denominator : GaussianNumerator) * p.numerator +
    C (p.denominator : GaussianNumerator) * q.numerator,
    p.denominator * q.denominator, Nat.mul_pos p.denominator_pos q.denominator_pos⟩

/-- Product numerators use ordinary Gaussian integer convolution. -/
noncomputable def mul (p q : GaussianScaledPolynomial) : GaussianScaledPolynomial :=
  ⟨p.numerator * q.numerator, p.denominator * q.denominator,
    Nat.mul_pos p.denominator_pos q.denominator_pos⟩

/-- Exponentiation raises the common denominator to the same power. -/
noncomputable def pow (p : GaussianScaledPolynomial) (n : ℕ) : GaussianScaledPolynomial :=
  ⟨p.numerator ^ n, p.denominator ^ n, Nat.pow_pos p.denominator_pos⟩

/-- Width bounds along products follow their ordinary numerator formula. -/
@[simp] theorem value_mul (p q : GaussianScaledPolynomial) :
    (p.mul q).value = p.value * q.value := by
  have hp : (p.denominator : ℚ) ≠ 0 := by exact_mod_cast p.denominator_pos.ne'
  have hq : (q.denominator : ℚ) ≠ 0 := by exact_mod_cast q.denominator_pos.ne'
  have he : (1 : ℚ) / ((p.denominator : ℚ) * q.denominator) =
      (1 / (p.denominator : ℚ)) * (1 / (q.denominator : ℚ)) := by field_simp
  simp only [value, mul, Nat.cast_mul, he, map_mul, Polynomial.map_mul]
  ring

/-- No reductions of the numerator and denominator are needed for powers. -/
@[simp] theorem value_pow (p : GaussianScaledPolynomial) (n : ℕ) :
    (p.pow n).value = p.value ^ n := by
  simp only [value, pow, Nat.cast_pow, ← one_div_pow, map_pow, Polynomial.map_pow, mul_pow]

/-- The exact addition operation agrees with field-polynomial addition. -/
@[simp] theorem value_add (p q : GaussianScaledPolynomial) :
    (p.add q).value = p.value + q.value := by
  have hp : (p.denominator : ℚ) ≠ 0 := by exact_mod_cast p.denominator_pos.ne'
  have hq : (q.denominator : ℚ) ≠ 0 := by exact_mod_cast q.denominator_pos.ne'
  have h1 : (1 : ℚ) / ((p.denominator : ℚ) * q.denominator) * q.denominator =
      1 / (p.denominator : ℚ) := by field_simp
  have h2 : (1 : ℚ) / ((p.denominator : ℚ) * q.denominator) * p.denominator =
      1 / (q.denominator : ℚ) := by field_simp
  have hnat (d : ℕ) :
      gaussianNumeratorEmbedding (d : GaussianNumerator) = algebraMap ℚ GaussianRational
        (d : ℚ) := by
    simp only [map_natCast]
  simp only [value, add, Nat.cast_mul, Polynomial.map_add, Polynomial.map_mul, map_C, hnat,
    mul_add, ← mul_assoc, ← map_mul, h1, h2]

end GaussianScaledPolynomial

end PolynomialSystems
