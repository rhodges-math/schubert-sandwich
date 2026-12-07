import SchubertSandwich.DyadicEvaluation.Arctangent
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Cast.Field

/-!
# Integer numerators for rational arctangent sums

A common factorial denominator writes each finite arctangent sum at a reciprocal integer
as one quotient of integers. The numerator uses only integer powers, sums and exact divisions.
-/

namespace DyadicEvaluation

open Finset

/-- A common positive denominator for the first `m` arctangent terms at `1/c`. -/
def arctanDenominator (c m : ℕ) : ℕ :=
  (2 * m + 1).factorial * c ^ (2 * m + 1)

/-- The signed integer numerator of the finite arctangent sum over its common denominator. -/
def arctanNumerator (c m : ℕ) : ℤ :=
  ∑ i ∈ range m, (-1) ^ i * ((2 * m + 1).factorial / (2 * i + 1) : ℕ) *
    (c : ℤ) ^ (2 * (m - i))

/-- The common arctangent denominator is positive when its reciprocal argument is positive. -/
theorem arctanDenominator_pos {c : ℕ} (hc : 0 < c) (m : ℕ) :
    0 < arctanDenominator c m := by
  exact Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos hc)

/-- Each odd arctangent denominator divides the factorial common denominator. -/
theorem arctan_term_dvd_factorial {m i : ℕ} (hi : i < m) :
    2 * i + 1 ∣ (2 * m + 1).factorial :=
  Nat.dvd_factorial (by omega) (by omega)

/-- A common-denominator integer term equals the corresponding rational arctangent term. -/
theorem arctan_term_quotient {c m i : ℕ} (hc : 0 < c) (hi : i < m) :
    ((((-1 : ℤ) ^ i * ((2 * m + 1).factorial / (2 * i + 1) : ℕ) *
      (c : ℤ) ^ (2 * (m - i)) : ℤ) : ℚ) / arctanDenominator c m) =
      (-1 : ℚ) ^ i * (1 / c : ℚ) ^ (2 * i + 1) / (2 * i + 1) := by
  have hdiv := arctan_term_dvd_factorial hi
  have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hc
  have hfac : ((2 * m + 1).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos (2 * m + 1))
  have hodd : (2 * i + 1 : ℚ) ≠ 0 := by positivity
  have hpower : (c : ℚ) ^ (2 * m + 1) =
      (c : ℚ) ^ (2 * (m - i)) * (c : ℚ) ^ (2 * i + 1) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
    arctanDenominator, Nat.cast_mul, Nat.cast_pow]
  rw [Nat.cast_div_charZero hdiv]
  push_cast
  rw [div_pow, one_pow]
  field_simp
  rw [hpower]

/-- Dividing the integer numerator by the common denominator gives the finite arctangent sum. -/
theorem arctanNumerator_div_denominator {c : ℕ} (hc : 0 < c) (m : ℕ) :
    (arctanNumerator c m : ℚ) / arctanDenominator c m = arctanApprox (1 / c) m := by
  simp only [arctanNumerator, Int.cast_sum, sum_div, arctanApprox]
  exact sum_congr rfl fun i hi => arctan_term_quotient hc (mem_range.mp hi)

/-- A factorial is bounded by a power of two whose exponent is quadratic in its argument. -/
theorem factorial_le_two_pow_sq (n : ℕ) : n.factorial ≤ 2 ^ (n * n) := by
  calc
    n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) n
    _ = 2 ^ (n * n) := by rw [← pow_mul]

/-- The common denominator at a reciprocal argument below 256 has polynomial binary length. -/
theorem arctanDenominator_le_two_pow {c : ℕ} (hc : c ≤ 256) (m : ℕ) :
    arctanDenominator c m ≤ 2 ^ (32 * (m + 1) ^ 2) := by
  have hc' : c ≤ 2 ^ 8 := by norm_num at ⊢; exact hc
  calc
    arctanDenominator c m ≤
        2 ^ ((2 * m + 1) * (2 * m + 1)) * (2 ^ 8) ^ (2 * m + 1) :=
      Nat.mul_le_mul (factorial_le_two_pow_sq _) (Nat.pow_le_pow_left hc' _)
    _ = 2 ^ ((2 * m + 1) * (2 * m + 1) + 8 * (2 * m + 1)) := by
      rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (32 * (m + 1) ^ 2) := Nat.pow_le_pow_right (by decide) (by nlinarith)

/-- The common numerator's magnitude is at most the number of terms times the denominator. -/
theorem arctanNumerator_abs_le {c : ℕ} (hc : 1 ≤ c) (m : ℕ) :
    |arctanNumerator c m| ≤ m * (arctanDenominator c m : ℤ) := by
  unfold arctanNumerator
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ i ∈ range m, |(-1 : ℤ) ^ i * ((2 * m + 1).factorial / (2 * i + 1) : ℕ) *
        (c : ℤ) ^ (2 * (m - i))| ≤ ∑ _i ∈ range m, (arctanDenominator c m : ℤ) := by
      apply sum_le_sum
      intro i hi
      have hexp : 2 * (m - i) ≤ 2 * m + 1 := by omega
      have hnat := Nat.mul_le_mul (Nat.div_le_self (2 * m + 1).factorial (2 * i + 1))
        (Nat.pow_le_pow_right hc hexp)
      norm_num [abs_mul, abs_pow, arctanDenominator]
      exact_mod_cast hnat
    _ = m * (arctanDenominator c m : ℤ) := by rw [sum_const, card_range, nsmul_eq_mul]

/-- The common numerator at a bounded reciprocal argument has polynomial binary length. -/
theorem arctanNumerator_abs_le_two_pow {c : ℕ} (hc : 1 ≤ c) (hcbound : c ≤ 256) (m : ℕ) :
    |arctanNumerator c m| ≤ (2 : ℤ) ^ (64 * (m + 1) ^ 2) := by
  have hden : (arctanDenominator c m : ℤ) ≤ (2 : ℤ) ^ (32 * (m + 1) ^ 2) := by
    exact_mod_cast arctanDenominator_le_two_pow hcbound m
  have hm : (m : ℤ) ≤ (2 : ℤ) ^ m := by
    exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n := m)))
  calc
    |arctanNumerator c m| ≤ m * (arctanDenominator c m : ℤ) :=
      arctanNumerator_abs_le hc m
    _ ≤ (2 : ℤ) ^ m * (2 : ℤ) ^ (32 * (m + 1) ^ 2) :=
      mul_le_mul hm hden (Nat.cast_nonneg (arctanDenominator c m))
        (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) m)
    _ = (2 : ℤ) ^ (m + 32 * (m + 1) ^ 2) := by rw [pow_add]
    _ ≤ (2 : ℤ) ^ (64 * (m + 1) ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (by nlinarith)

end DyadicEvaluation
