import SchubertSandwich.DyadicEvaluation.ArctanIntegers
import SchubertSandwich.DyadicEvaluation.Trigonometric

/-!
# Integer numerators for rational sine and cosine sums

A shared factorial denominator expresses sine and cosine Taylor sums at any rational argument
as integer quotients. A boolean selects odd sine exponents or even cosine exponents.
-/

namespace DyadicEvaluation

open Finset

/-- A common-denominator integer term of a sine or cosine Taylor sum. -/
def trigNumeratorTerm (isSin : Bool) (p : ℤ) (t m i : ℕ) : ℤ :=
  (-1) ^ i * p ^ (2 * i + isSin.toNat) *
    (t : ℤ) ^ (2 * m + 1 - (2 * i + isSin.toNat)) *
      ((2 * m + 1).factorial / (2 * i + isSin.toNat).factorial : ℕ)

/-- The integer numerator of a sine or cosine Taylor sum at the quotient `p/t`. -/
def trigNumerator (isSin : Bool) (p : ℤ) (t m : ℕ) : ℤ :=
  ∑ i ∈ range m, trigNumeratorTerm isSin p t m i

/-- Either parity of an indexed Taylor term fits in the shared odd degree bound. -/
theorem trig_degree_le {m i : ℕ} (hi : i ≤ m) (isSin : Bool) :
    2 * i + isSin.toNat ≤ 2 * m + 1 := by
  cases isSin <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-- Every Taylor factorial denominator divides the common factorial. -/
theorem trig_term_factorial_dvd {m i : ℕ} (hi : i ≤ m) (isSin : Bool) :
    (2 * i + isSin.toNat).factorial ∣ (2 * m + 1).factorial :=
  Nat.factorial_dvd_factorial (trig_degree_le hi isSin)

/-- A common-denominator integer Taylor term equals its rational Taylor term. -/
theorem trig_term_quotient (isSin : Bool) (p : ℤ) {t m i : ℕ}
    (ht : 0 < t) (hi : i ≤ m) :
    (trigNumeratorTerm isSin p t m i : ℚ) / arctanDenominator t m =
      (-1 : ℚ) ^ i * ((p : ℚ) / t) ^ (2 * i + isSin.toNat) /
        (2 * i + isSin.toNat).factorial := by
  have hdegree := trig_degree_le hi isSin
  have hdiv := trig_term_factorial_dvd hi isSin
  have ht0 : (t : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ht
  have hfac : ((2 * m + 1).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos (2 * m + 1))
  have hterm : ((2 * i + isSin.toNat).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos (2 * i + isSin.toNat))
  have hpower : (t : ℚ) ^ (2 * m + 1) =
      (t : ℚ) ^ (2 * m + 1 - (2 * i + isSin.toNat)) *
        (t : ℚ) ^ (2 * i + isSin.toNat) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [trigNumeratorTerm, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast,
    arctanDenominator, Nat.cast_mul, Nat.cast_pow]
  rw [Nat.cast_div_charZero hdiv, div_pow]
  field_simp
  simp only [mul_comm] at hpower ⊢
  rw [hpower]
  ring

/-- The integer quotient represents the selected parity of the rational Taylor sum. -/
theorem trigNumerator_div_denominator (isSin : Bool) (p : ℤ) {t : ℕ} (ht : 0 < t) (m : ℕ) :
    (trigNumerator isSin p t m : ℚ) / arctanDenominator t m =
      ∑ i ∈ range m, (-1 : ℚ) ^ i * ((p : ℚ) / t) ^ (2 * i + isSin.toNat) /
        (2 * i + isSin.toNat).factorial := by
  simp only [trigNumerator, Int.cast_sum, sum_div]
  exact sum_congr rfl fun i hi => trig_term_quotient isSin p ht
    (Nat.le_of_lt (mem_range.mp hi))

/-- The odd-parity integer quotient is the finite rational sine sum. -/
theorem sinNumerator_div_denominator (p : ℤ) {t : ℕ} (ht : 0 < t) (m : ℕ) :
    (trigNumerator true p t m : ℚ) / arctanDenominator t m = sinApprox ((p : ℚ) / t) m := by
  simpa only [Bool.toNat_true, sinApprox] using trigNumerator_div_denominator true p ht m

/-- The even-parity integer quotient is the finite rational cosine sum. -/
theorem cosNumerator_div_denominator (p : ℤ) {t : ℕ} (ht : 0 < t) (m : ℕ) :
    (trigNumerator false p t m : ℚ) / arctanDenominator t m = cosApprox ((p : ℚ) / t) m := by
  simpa only [Bool.toNat_false, Nat.add_zero, cosApprox] using
    trigNumerator_div_denominator false p ht m

end DyadicEvaluation
