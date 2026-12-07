
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common dyadic precision budget for the recursive splitting computation -/

namespace PolynomialSystems

private theorem dyadic_cancel (a b : ℕ) :
    (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (a + b) = (1 / 2 : ℝ) ^ b := by
  rw [pow_add, ← mul_assoc, ← mul_pow]
  norm_num

/-- A polynomial coefficient precision suffices for matching the roots after
one approximate factorization. -/
theorem neffFactorPrecision_small (degree radiusExponent matchPrecision : ℕ) :
    let bits := degree * (radiusExponent + matchPrecision + 1) + 2
    (degree + 1 : ℝ) * ((1 / 2 : ℝ) ^ bits * ((2 : ℝ) ^ radiusExponent) ^ degree) <
      ((1 / 2 : ℝ) ^ matchPrecision) ^ degree := by
  let d := degree
  let r := radiusExponent
  let s := matchPrecision
  let bits := d * (r + s + 1) + 2
  have hd : (d + 1 : ℝ) ≤ 2 ^ d := by
    change (degree + 1 : ℝ) ≤ 2 ^ degree
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := degree)))
  change (d + 1 : ℝ) * ((1 / 2 : ℝ) ^ bits * ((2 : ℝ) ^ r) ^ d) <
    ((1 / 2 : ℝ) ^ s) ^ d
  rw [← pow_mul, ← pow_mul]
  refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans_lt ?_
  have hbits : bits = (d + r * d) + (s * d + 2) := by dsimp [bits]; ring
  rw [hbits]
  calc
    _ = (2 : ℝ) ^ (d + r * d) * (1 / 2 : ℝ) ^ ((d + r * d) + (s * d + 2)) := by
      rw [pow_add (2 : ℝ)]
      ring
    _ = (1 / 2 : ℝ) ^ (s * d + 2) := dyadic_cancel _ _
    _ < _ := by
      rw [pow_add]
      norm_num


/-- The common geometric panel envelope needs only polynomially many Taylor
terms in the maximum degree, radius bit bound, clearance bit bound and accuracy. -/
theorem neffTaylorPrecision_enough (degree moment radiusBits separationBits lengthBits
    precision : ℕ)
    (hmoment : moment ≤ degree) {B δ length : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ)
    (hL : 0 ≤ length) (hBbound : B ≤ (2 : ℝ) ^ radiusBits)
    (hδbound : (1 / 2 : ℝ) ^ separationBits ≤ δ) (hLbound : length ≤ (2 : ℝ) ^ lengthBits) :
    let total := degree + radiusBits * degree + separationBits + lengthBits
    let terms := total + precision
    ((((degree : ℝ) * B ^ moment) / (2 * δ)) * (1 / 2 : ℝ) ^ terms) * length ≤
      (1 / 2 : ℝ) ^ precision := by
  let k := degree + radiusBits * degree + separationBits + lengthBits
  let terms := k + precision
  have hdegree : (degree : ℝ) ≤ 2 ^ degree := by
    exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n := degree)))
  have hp : B ^ moment ≤ (2 : ℝ) ^ (radiusBits * degree) := by
    rw [pow_mul]
    refine (pow_le_pow_left₀ hB hBbound _).trans
      (pow_le_pow_right₀ (by exact one_le_pow₀ (by norm_num)) hmoment)
  have hinv : (2 * δ)⁻¹ ≤ (2 : ℝ) ^ separationBits := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 2 * δ)).mpr
    have h := mul_le_mul_of_nonneg_left hδbound (by positivity : 0 ≤ (2 : ℝ) ^ separationBits)
    have hcancel : (2 : ℝ) ^ separationBits * (1 / 2 : ℝ) ^ separationBits = 1 := by
      rw [← mul_pow]
      norm_num
    rw [hcancel] at h
    nlinarith
  have hb : ((degree : ℝ) * B ^ moment) / (2 * δ) ≤
      (2 : ℝ) ^ (degree + radiusBits * degree + separationBits) := by
    rw [div_eq_mul_inv, pow_add, pow_add]
    exact mul_le_mul (mul_le_mul hdegree hp (by positivity) (by positivity)) hinv
      (by positivity) (by positivity)
  change _ ≤ _
  calc
    _ ≤ (2 : ℝ) ^ (degree + radiusBits * degree + separationBits) * (1 / 2 : ℝ) ^ terms *
        (2 : ℝ) ^ lengthBits := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hb (by positivity)) hLbound hL (by positivity)
    _ = (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k + precision) := by
      dsimp [k, terms]
      rw [pow_add (2 : ℝ) (degree + radiusBits * degree + separationBits) lengthBits]
      ring
    _ = _ := dyadic_cancel _ _

end PolynomialSystems
