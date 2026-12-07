import SchubertSandwich.DyadicEvaluation.TrigIntegers

/-!
# Binary-size bounds for rational Taylor sums

When the numerator and denominator of a rational argument have at most `L` bits, the common
integer Taylor numerator and denominator have binary length quadratic in `m+L+1`.
-/

namespace DyadicEvaluation

open Finset

/-- A common series denominator has binary length bounded by the factorial and power budgets. -/
theorem seriesDenominator_le_two_pow {t L : ℕ} (ht : t ≤ 2 ^ L) (m : ℕ) :
    arctanDenominator t m ≤ 2 ^ ((2 * m + 1) ^ 2 + L * (2 * m + 1)) := by
  calc
    arctanDenominator t m ≤
        2 ^ ((2 * m + 1) * (2 * m + 1)) * (2 ^ L) ^ (2 * m + 1) :=
      Nat.mul_le_mul (factorial_le_two_pow_sq _) (Nat.pow_le_pow_left ht _)
    _ = 2 ^ ((2 * m + 1) ^ 2 + L * (2 * m + 1)) := by
      rw [← pow_mul, ← pow_add, pow_two]

/-- A numerator term is bounded by one common factorial-and-power binary budget. -/
theorem trigNumeratorTerm_abs_le (isSin : Bool) {p : ℤ} {t L m i : ℕ}
    (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L) (hi : i ≤ m) :
    |trigNumeratorTerm isSin p t m i| ≤
      (2 : ℤ) ^ ((2 * m + 1) ^ 2 + L * (2 * m + 1)) := by
  have hdegree := trig_degree_le hi isSin
  have ht' : (t : ℤ) ≤ (2 : ℤ) ^ L := by exact_mod_cast ht
  have hproduct : |p| ^ (2 * i + isSin.toNat) *
      (t : ℤ) ^ (2 * m + 1 - (2 * i + isSin.toNat)) ≤
        (2 : ℤ) ^ (L * (2 * m + 1)) := by
    calc
      _ ≤ ((2 : ℤ) ^ L) ^ (2 * i + isSin.toNat) *
          ((2 : ℤ) ^ L) ^ (2 * m + 1 - (2 * i + isSin.toNat)) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg p) hp _)
          (pow_le_pow_left₀ (Nat.cast_nonneg t) ht' _) (by positivity) (by positivity)
      _ = (2 : ℤ) ^ (L * (2 * m + 1)) := by
        rw [← pow_add]
        have heq : 2 * i + isSin.toNat + (2 * m + 1 - (2 * i + isSin.toNat)) =
            2 * m + 1 := by omega
        rw [heq, ← pow_mul]
  have hquot : (((2 * m + 1).factorial /
      (2 * i + isSin.toNat).factorial : ℕ) : ℤ) ≤ ((2 * m + 1).factorial : ℤ) := by
    exact_mod_cast Nat.div_le_self (2 * m + 1).factorial (2 * i + isSin.toNat).factorial
  have hfac : ((2 * m + 1).factorial : ℤ) ≤ (2 : ℤ) ^ ((2 * m + 1) ^ 2) := by
    simpa only [pow_two] using (show ((2 * m + 1).factorial : ℤ) ≤
      (2 : ℤ) ^ ((2 * m + 1) * (2 * m + 1)) by
        exact_mod_cast factorial_le_two_pow_sq (2 * m + 1))
  calc
    |trigNumeratorTerm isSin p t m i| = |p| ^ (2 * i + isSin.toNat) *
        (t : ℤ) ^ (2 * m + 1 - (2 * i + isSin.toNat)) *
          (((2 * m + 1).factorial / (2 * i + isSin.toNat).factorial : ℕ) : ℤ) := by
      simp only [trigNumeratorTerm, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg (α := ℤ) t), abs_of_nonneg (Nat.cast_nonneg (α := ℤ)
          ((2 * m + 1).factorial / (2 * i + isSin.toNat).factorial))]
    _ ≤ (2 : ℤ) ^ (L * (2 * m + 1)) * (2 : ℤ) ^ ((2 * m + 1) ^ 2) :=
      mul_le_mul hproduct (hquot.trans hfac) (Nat.cast_nonneg _)
        (pow_nonneg (by norm_num) _)
    _ = (2 : ℤ) ^ ((2 * m + 1) ^ 2 + L * (2 * m + 1)) := by
      rw [← pow_add, Nat.add_comm]

/-- The common numerator is bounded by its number of terms times the term budget. -/
theorem trigNumerator_abs_le (isSin : Bool) {p : ℤ} {t L : ℕ}
    (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L) (m : ℕ) :
    |trigNumerator isSin p t m| ≤
      (m : ℤ) * (2 : ℤ) ^ ((2 * m + 1) ^ 2 + L * (2 * m + 1)) := by
  unfold trigNumerator
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range m, (2 : ℤ) ^ ((2 * m + 1) ^ 2 + L * (2 * m + 1)) :=
      sum_le_sum fun i hi => trigNumeratorTerm_abs_le isSin hp ht
        (Nat.le_of_lt (mem_range.mp hi))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- A quadratic exponent covers all factorial, rational-power and summation budgets. -/
theorem trig_exponent_le (m L : ℕ) :
    m + (2 * m + 1) ^ 2 + L * (2 * m + 1) ≤ 64 * (m + L + 1) ^ 2 := by
  nlinarith [Nat.zero_le (m ^ 2), Nat.zero_le (L ^ 2), Nat.zero_le (m * L)]

/-- Rational Taylor numerator magnitudes have a quadratic binary-length bound. -/
theorem trigNumerator_abs_le_two_pow (isSin : Bool) {p : ℤ} {t L : ℕ}
    (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L) (m : ℕ) :
    |trigNumerator isSin p t m| ≤ (2 : ℤ) ^ (64 * (m + L + 1) ^ 2) := by
  have hm : (m : ℤ) ≤ (2 : ℤ) ^ m := by
    exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n := m)))
  calc
    _ ≤ (m : ℤ) * (2 : ℤ) ^ ((2 * m + 1) ^ 2 + L * (2 * m + 1)) :=
      trigNumerator_abs_le isSin hp ht m
    _ ≤ (2 : ℤ) ^ m * (2 : ℤ) ^ ((2 * m + 1) ^ 2 + L * (2 * m + 1)) :=
      mul_le_mul_of_nonneg_right hm (pow_nonneg (by norm_num) _)
    _ = (2 : ℤ) ^ (m + (2 * m + 1) ^ 2 + L * (2 * m + 1)) := by
      rw [← pow_add, Nat.add_assoc]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (trig_exponent_le m L)

/-- The shared rational Taylor denominator has the same quadratic binary-length budget. -/
theorem trigDenominator_le_two_pow {t L : ℕ} (ht : t ≤ 2 ^ L) (m : ℕ) :
    arctanDenominator t m ≤ 2 ^ (64 * (m + L + 1) ^ 2) :=
  (seriesDenominator_le_two_pow ht m).trans (Nat.pow_le_pow_right (by decide) (by
    have h := trig_exponent_le m L
    omega))

end DyadicEvaluation
