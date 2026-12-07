import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelDerivative
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Integer.DerivativePrefix

/-! # Integer coefficient bounds for the derivative bank -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

/-- Every derivative through the degree of a characteristic-zero polynomial is nonzero. -/
theorem integer_iteratedDerivative_ne_zero {p : ℤ[X]} (hp : p ≠ 0) {order : ℕ}
    (horder : order ≤ p.natDegree) : derivative^[order] p ≠ 0 := by
  intro h
  have hcoeff := congrArg (fun f : ℤ[X] => f.coeff (p.natDegree - order)) h
  rw [coeff_iterate_derivative, coeff_zero, Nat.sub_add_cancel horder, coeff_natDegree,
    nsmul_eq_mul] at hcoeff
  have hpos : 0 < p.natDegree.descFactorial order := Nat.descFactorial_pos.mpr horder
  exact (mul_ne_zero (by exact_mod_cast hpos.ne') (leadingCoeff_ne_zero.mpr hp)) hcoeff

/-- Falling factorial weights contribute at most the square of the degree in magnitude bits. -/
theorem integer_iteratedDerivative_coeff_bound {p : ℤ[X]} {degree bits : ℕ}
    (hd : p.natDegree ≤ degree) (hc : ∀ i, |p.coeff i| ≤ (2 : ℤ) ^ bits)
    (order i : ℕ) (horder : order ≤ degree) :
    |(derivative^[order] p).coeff i| ≤ (2 : ℤ) ^ (bits + degree * degree) := by
  rw [coeff_iterate_derivative, nsmul_eq_mul]
  by_cases h : i + order ≤ degree
  · have hfall : (i + order).descFactorial order ≤ 2 ^ (degree * degree) := by
      calc
        _ ≤ (i + order) ^ order := Nat.descFactorial_le_pow _ _
        _ ≤ degree ^ order := Nat.pow_le_pow_left h _
        _ ≤ (2 ^ degree) ^ order := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ ≤ _ := by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left degree horder)
    have hm : ((i + order).descFactorial order : ℤ) ≤ (2 : ℤ) ^ (degree * degree) := by
      exact_mod_cast hfall
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), pow_add, mul_comm ((2 : ℤ) ^ bits)]
    exact mul_le_mul hm (hc _) (abs_nonneg _) (by positivity)
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge h)), mul_zero, abs_zero]
    positivity

end PolynomialSystems

namespace RelativizedClasses

open Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The modular falling factorial circuit reads the exact iterated integer derivative. -/
theorem parallelIntegerDerivativeSchedule_eval {q order : ℕ} (p : ℤ[X])
    (hp : p.natDegree < 2 ^ q) (ho : order < 2 ^ q) (degree bit : Fin (2 ^ q)) :
    (parallelDerivativeSchedule q order).circuit.eval
      (polynomialPrefixBits (p.map (Int.castRingHom (Word q)))) (polynomialPrefixAddress
        degree bit) =
      modularBit ((derivative^[order] p).coeff degree.val : Word q) bit := by
  have h := parallelDerivativeSchedule_eval (p.map (Int.castRingHom (Word q)))
    ((natDegree_map_le (f := Int.castRingHom (Word q))).trans_lt hp) ho degree bit
  rw [Polynomial.iterate_derivative_map, coeff_map, Int.coe_castRingHom] at h
  exact h

end RelativizedClasses
