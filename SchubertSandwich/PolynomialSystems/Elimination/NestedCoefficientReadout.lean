import SchubertSandwich.PolynomialSystems.Elimination.NestedParameterOrder
import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Coefficient addresses for successive parameter and coordinate extraction -/

namespace PolynomialSystems

open MvPolynomial

variable {σ K : Type*} [Field K]

private theorem first_parameter_coeff {p q : MvPolynomial σ (Polynomial K)} {k : ℕ}
    (h : p = C (Polynomial.X ^ k) * q) (e : σ →₀ ℕ) :
    (p.coeff e).coeff k = (specializePolynomial 0 q).coeff e := by
  rw [h, coeff_C_mul, specializePolynomial, coeff_map]
  change (Polynomial.X ^ k * q.coeff e).coeff k = (q.coeff e).eval 0
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  simpa only [zero_add] using Polynomial.coeff_X_pow_mul (q.coeff e) k 0

/-- The two orders are coefficient indices in the original nested polynomial. -/
theorem coeff_nested_order_eq {p q : MvPolynomial σ (Polynomial (Polynomial K))}
    {r : MvPolynomial σ (Polynomial K)} {k j : ℕ}
    (hp : p = C (Polynomial.X ^ k) * q)
    (hq : map (Polynomial.evalRingHom 0) q = C (Polynomial.X ^ j) * r)
    (e : σ →₀ ℕ) :
    ((p.coeff e).coeff k).coeff j = (specializePolynomial 0 r).coeff e := by
  rw [hp, coeff_C_mul]
  have h₀ : (Polynomial.X ^ k * q.coeff e).coeff k = (q.coeff e).coeff 0 := by
    simpa only [zero_add] using Polynomial.coeff_X_pow_mul (q.coeff e) k 0
  rw [h₀, Polynomial.coeff_zero_eq_eval_zero]
  have h₁ : (q.coeff e).eval 0 = (map (Polynomial.evalRingHom 0) q).coeff e := by
    rw [coeff_map]
    rfl
  rw [h₁]
  exact first_parameter_coeff hq e

end PolynomialSystems
