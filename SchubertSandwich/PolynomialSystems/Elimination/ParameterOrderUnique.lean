import SchubertSandwich.PolynomialSystems.Elimination.CoefficientOrder
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Uniqueness of the normalization by the lowest parameter power -/

namespace PolynomialSystems

open MvPolynomial

variable {σ K : Type*} [Field K]

private theorem parameterOrder_le_of_factor_eq {a b : ℕ}
    {p q : MvPolynomial σ (Polynomial K)} (hp : specializePolynomial 0 p ≠ 0)
    (he : C (Polynomial.X ^ a) * p = C (Polynomial.X ^ b) * q) : b ≤ a := by
  by_contra! h
  have hab : b = a + (b - a) := (Nat.add_sub_of_le h.le).symm
  conv_rhs at he => rw [hab, pow_add, map_mul, mul_assoc]
  have hn : (C (Polynomial.X ^ a) : MvPolynomial σ (Polynomial K)) ≠ 0 :=
    C_ne_zero.mpr (pow_ne_zero _ Polynomial.X_ne_zero)
  have hq := (mul_left_cancel₀ hn he)
  apply hp
  change map (Polynomial.evalRingHom 0) p = 0
  have hx : Polynomial.evalRingHom (0 : K) Polynomial.X = 0 := Polynomial.eval_X
  rw [hq, map_mul, map_C, map_pow, hx, zero_pow (Nat.sub_ne_zero_of_lt h), map_zero, zero_mul]

/-- Two polynomial factorizations with a nonvanishing specialization of the
remaining factor at zero have the same order and remaining factor. -/
theorem parameter_order_unique {a b : ℕ} {p q : MvPolynomial σ (Polynomial K)}
    (hp : specializePolynomial 0 p ≠ 0) (hq : specializePolynomial 0 q ≠ 0)
    (he : C (Polynomial.X ^ a) * p = C (Polynomial.X ^ b) * q) : a = b ∧ p = q := by
  have hab := le_antisymm (parameterOrder_le_of_factor_eq hq he.symm)
    (parameterOrder_le_of_factor_eq hp he)
  refine ⟨hab, ?_⟩
  subst b
  exact mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero _ Polynomial.X_ne_zero)) he

end PolynomialSystems
