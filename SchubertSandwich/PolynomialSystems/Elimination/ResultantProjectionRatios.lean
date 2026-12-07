import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Taylor

/-! # Recovering affine coordinates from a repeated linear factor -/

namespace PolynomialSystems

open Polynomial

variable {K : Type*} [Field K]

private theorem taylor_shift_power (t : K) (q : K[X]) (m : ℕ) :
    taylor t ((X - C t) ^ m * q) = X ^ m * taylor t q := by
  rw [taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right]

/-- The first possible coefficient of a polynomial with a specified root factor. -/
theorem taylorCoeff_shift_power (t : K) (q : K[X]) (m : ℕ) :
    (taylor t ((X - C t) ^ m * q)).coeff m = q.eval t := by
  rw [taylor_shift_power, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    taylor_coeff_zero]

/-- Lower Taylor coefficients vanish below the power of the root factor. -/
theorem taylorCoeff_shift_power_low (t : K) (q : K[X]) {m j : ℕ} (hj : j < m) :
    (taylor t ((X - C t) ^ m * q)).coeff j = 0 := by
  rw [taylor_shift_power, coeff_X_pow_mul', ite_eq_right (not_le_of_gt hj)]

/-- The partial derivative ratio recovers a coordinate when all occurrences of the selected
projective point have the same normalized linear factor. Taylor coefficients cancel the
derivative factorials, leaving an explicit factor of the multiplicity in the denominator. -/
theorem resultantCoordinate_ratio [CharZero K] {σ : Type*}
    (specialize : MvPolynomial σ K →ₐ[K] K[X]) (L H : MvPolynomial σ K)
    (coordinate : σ) (t value : K) (m : ℕ)
    (hL : specialize L = X - C t) (hd : MvPolynomial.pderiv coordinate L = MvPolynomial.C value)
    (hH : (specialize H).eval t ≠ 0) :
    let R := L ^ (m + 1) * H
    let denom := (taylor t (specialize R)).coeff (m + 1)
    let numer := (taylor t (specialize (MvPolynomial.pderiv coordinate R))).coeff m
    denom ≠ 0 ∧ numer / ((↑(m + 1) : K) * denom) = value := by
  let S := X - C t
  let Q := specialize H
  have hn : (↑(m + 1) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdenom : (taylor t (specialize (L ^ (m + 1) * H))).coeff (m + 1) = Q.eval t := by
    rw [map_mul, map_pow, hL, taylorCoeff_shift_power]
  have hc : specialize (MvPolynomial.C value) = C value := specialize.commutes value
  have hpderiv : specialize (MvPolynomial.pderiv coordinate (L ^ (m + 1) * H)) =
      S ^ m * (C ((↑(m + 1) : K) * value) * Q) +
        S ^ (m + 1) * specialize (MvPolynomial.pderiv coordinate H) := by
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
      show m + 1 - 1 = m by omega, hd, map_add, map_mul, map_pow, hL, hc, map_natCast]
    dsimp only [S, Q]
    ac_rfl
  have hnum : (taylor t (specialize (MvPolynomial.pderiv coordinate (L ^ (m + 1) * H)))).coeff m =
      (↑(m + 1) : K) * value * Q.eval t := by
    rw [hpderiv, map_add, coeff_add, taylorCoeff_shift_power,
      taylorCoeff_shift_power_low _ _ (Nat.lt_succ_self _), add_zero, eval_mul, eval_C]
  dsimp only
  rw [hdenom, hnum]
  refine ⟨hH, (div_eq_iff (mul_ne_zero hn hH)).mpr ?_⟩
  ac_rfl

end PolynomialSystems
