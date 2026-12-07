
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.LinearCombination

/-! # Removing common factors from a polynomial remainder chain -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- Dividing by the Euclidean gcd leaves a coprime pair. -/
theorem coprime_div_euclidean_gcd {u v : K[X]} (hgcd : EuclideanDomain.gcd u v ≠ 0) :
    IsCoprime (u / EuclideanDomain.gcd u v) (v / EuclideanDomain.gcd u v) := by
  let _ : GCDMonoid K[X] := EuclideanDomain.gcdMonoid _
  exact isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hgcd

omit [DecidableEq K] in
/-- A common nonzero factor cancels in the quotient of two polynomials. -/
theorem polynomial_quotient_cancel_common_factor (p q d : K[X]) (hd : d ≠ 0) (hq : q ≠ 0) :
    (d * p) / (d * q) = p / q := by
  apply mul_left_cancel₀ (mul_ne_zero hd hq)
  have hl := EuclideanDomain.div_add_mod (d * p) (d * q)
  rw [mul_mod_mul_left] at hl
  linear_combination hl - d * (EuclideanDomain.div_add_mod p q)

end PolynomialSystems
