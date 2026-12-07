import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Arithmetic.IntegerComponents
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Moment.Numerator
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Integer.DerivativeBounds

/-! # Derive a moment numerator by differentiating its two integer planes -/

namespace PolynomialSystems.GaussianScaledPolynomial

open Polynomial
open scoped Polynomial

/-- The moment shift routes the same integer coordinate in both Gaussian planes. -/
theorem momentNumerator_component {p : GaussianScaledPolynomial} {degree : ℕ}
    (h : p.numerator.natDegree ≤ degree) (moment : ℕ) (imag : Bool) :
    (p.momentNumerator moment).integerComponentNumerator imag (moment + (degree - 1)) =
      X ^ moment * (p.integerComponentNumerator imag degree).derivative := by
  ext i
  rw [integerComponentNumerator_coeff (momentNumerator_natDegree_le p moment degree h),
    momentNumerator_coeff, coeff_X_pow_mul']
  by_cases h₀ : moment ≤ i
  · rw [ite_eq_left h₀, ite_eq_left h₀, coeff_derivative, integerComponentNumerator_coeff h]
    cases imag <;> simp [PolynomialSystems.QuadraticComponents.component, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one]
  · rw [ite_eq_right h₀, ite_eq_right h₀]
    cases imag <;> simp [PolynomialSystems.QuadraticComponents.component]

end PolynomialSystems.GaussianScaledPolynomial
