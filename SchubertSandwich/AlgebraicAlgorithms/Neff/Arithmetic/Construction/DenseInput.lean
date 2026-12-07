import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.OutputRounding
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.TaylorPanel
import Mathlib.Data.Rat.Floor

/-! # Integer input and rational output for specified-precision root lists -/

namespace RelativizedClasses

open Polynomial
open scoped Polynomial

/-- Keep the dense coefficients integral when constructing the root lists. -/
noncomputable def RootApproximationData.integralPolynomial (input : RootApproximationData) : ℤ[X] :=
  ∑ i : Fin (input.degree + 1), monomial i.val (input.coefficient i)

/-- Complexification recovers the polynomial in the indexed specification. -/
theorem RootApproximationData.integralPolynomial_map (input : RootApproximationData) :
    input.integralPolynomial.map (Int.castRingHom ℂ) = input.polynomial := by
  classical
  simp only [RootApproximationData.integralPolynomial, RootApproximationData.polynomial,
    Polynomial.map_sum, map_monomial, Int.coe_castRingHom]

/-- The integral input has the specified degree. -/
theorem RootApproximationData.integralPolynomial_natDegree (input : RootApproximationData) :
    input.integralPolynomial.natDegree = input.degree := by
  rw [← natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective
    input.integralPolynomial,
    input.integralPolynomial_map, input.natDegree_polynomial]

/-- The specified leading coefficient makes the integral polynomial nonzero. -/
theorem RootApproximationData.integralPolynomial_ne_zero (input : RootApproximationData) :
    input.integralPolynomial ≠ 0 := by
  intro h
  have hm := input.integralPolynomial_map
  rw [h, Polynomial.map_zero] at hm
  have hc := input.coeff_polynomial (Fin.last input.degree)
  rw [← hm, coeff_zero] at hc
  exact input.leading_ne_zero (by exact_mod_cast hc.symm)

/-- The integer coefficients lie within the specified magnitude bound. -/
theorem RootApproximationData.integralPolynomial_height (input : RootApproximationData) (i : ℕ) :
    |(input.integralPolynomial.coeff i : ℝ)| ≤ (2 : ℝ) ^ input.coefficientBits := by
  classical
  by_cases hi : i < input.degree + 1
  · let j : Fin (input.degree + 1) := ⟨i, hi⟩
    have hm := congrArg (fun p : ℂ[X] => p.coeff j.val) input.integralPolynomial_map
    rw [coeff_map, input.coeff_polynomial, Int.coe_castRingHom] at hm
    have hc : input.integralPolynomial.coeff i = input.coefficient j := by
      exact Int.cast_injective (α := ℂ) hm
    rw [hc, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast (input.coefficient_fits j).le
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [input.integralPolynomial_natDegree]; omega)]
    simp

end RelativizedClasses

namespace PolynomialSystems

open RelativizedClasses

/-- Round using a rational floor on each component of the computed pair. -/
def GaussianRational.dyadicNumerators (z : GaussianRational) (precision : ℕ) :
    ComplexDyadicNumerators :=
  (⌊(2 : ℚ) ^ (precision + 2) * z.re⌋, ⌊(2 : ℚ) ^ (precision + 2) * z.im⌋)

/-- Rational floor and real floor choose the same dyadic grid point. -/
theorem GaussianRational.dyadicNumerators_eq (z : GaussianRational) (precision : ℕ) :
    z.dyadicNumerators precision = floorComplexAtPrecision z.toComplex precision := by
  unfold GaussianRational.dyadicNumerators floorComplexAtPrecision
  congr 1
  · rw [← Rat.floor_cast (α := ℝ) ((2 : ℚ) ^ (precision + 2) * z.re)]
    simp [GaussianRational.toComplex]
  · rw [← Rat.floor_cast (α := ℝ) ((2 : ℚ) ^ (precision + 2) * z.im)]
    simp [GaussianRational.toComplex]

end PolynomialSystems
