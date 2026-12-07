import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Rational dyadic truncation

Truncating the quotient of a scaled numerator and its integer denominator gives a dyadic
rational. The signed remainder identity bounds its error strictly by one precision unit.
-/

namespace DyadicEvaluation

/-- The signed integer numerator obtained by truncating a rational at binary precision. -/
def dyadicNumerator (p t : ℤ) (a : ℕ) : ℤ := (p * (2 : ℤ) ^ a).tdiv t

/-- Truncation of an integer quotient to a dyadic rational with denominator `2^a`. -/
def dyadicTruncation (p t : ℤ) (a : ℕ) : ℚ := (dyadicNumerator p t a : ℚ) / (2 : ℚ) ^ a

/-- Signed integer truncation changes a real quotient by strictly less than one. -/
theorem tdiv_real_error_lt_one (p t : ℤ) (ht : 0 < t) :
    |((p.tdiv t : ℤ) : ℝ) - (p : ℝ) / t| < 1 := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hremI : |p.tmod t| < t :=
    abs_lt.mpr ⟨Int.lt_tmod_of_pos p ht, Int.tmod_lt_of_pos p ht⟩
  have hrem : |((p.tmod t : ℤ) : ℝ)| < (t : ℝ) := by exact_mod_cast hremI
  have heq : ((p.tdiv t : ℤ) : ℝ) * (t : ℝ) + (p.tmod t : ℤ) = (p : ℝ) := by
    exact_mod_cast Int.tdiv_mul_add_tmod p t
  have hsub : ((p.tdiv t : ℤ) : ℝ) - (p : ℝ) / t = -(p.tmod t : ℤ) / (t : ℝ) := by
    apply (eq_div_iff (ne_of_gt htR)).2
    rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt htR)]
    linarith
  rw [hsub, abs_div, abs_neg, abs_of_pos htR]
  exact (div_lt_one htR).2 hrem

/-- A dyadic truncation differs from the original rational quotient by one binary unit. -/
theorem dyadicTruncation_error (p t : ℤ) (ht : 0 < t) (a : ℕ) :
    |((dyadicTruncation p t a : ℚ) : ℝ) - (p : ℝ) / t| < (1 / 2 : ℝ) ^ a := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hpow : (0 : ℝ) < 2 ^ a := pow_pos (by norm_num) a
  have h := tdiv_real_error_lt_one (p * (2 : ℤ) ^ a) t ht
  have hscale : ((dyadicTruncation p t a : ℚ) : ℝ) - (p : ℝ) / t =
      (((dyadicNumerator p t a : ℤ) : ℝ) - ((p * (2 : ℤ) ^ a : ℤ) : ℝ) / t) / (2 : ℝ) ^ a := by
    push_cast [dyadicTruncation]
    field_simp
  rw [hscale, abs_div, abs_of_pos hpow]
  calc
    _ < 1 / (2 : ℝ) ^ a := div_lt_div_of_pos_right h hpow
    _ = (1 / 2 : ℝ) ^ a := by rw [one_div_pow]

/-- Truncated division never increases the absolute value of an integer numerator. -/
theorem dyadicNumerator_abs_le (p t : ℤ) (a : ℕ) :
    |dyadicNumerator p t a| ≤ |p| * (2 : ℤ) ^ a := by
  have h := Int.natAbs_tdiv_le_natAbs (p * (2 : ℤ) ^ a) t
  have h' : |(p * (2 : ℤ) ^ a).tdiv t| ≤ |p * (2 : ℤ) ^ a| := by
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
    exact_mod_cast h
  simpa only [dyadicNumerator, abs_mul, abs_pow, show |(2 : ℤ)| = 2 by norm_num] using h'

/-- Dyadic integer output lengths grow by at most the requested precision. -/
theorem dyadicNumerator_abs_le_two_pow {p : ℤ} (t : ℤ) {L : ℕ}
    (hp : |p| ≤ (2 : ℤ) ^ L) (a : ℕ) :
    |dyadicNumerator p t a| ≤ (2 : ℤ) ^ (L + a) := by
  calc
    _ ≤ |p| * (2 : ℤ) ^ a := dyadicNumerator_abs_le p t a
    _ ≤ (2 : ℤ) ^ L * 2 ^ a := mul_le_mul_of_nonneg_right hp (pow_nonneg (by norm_num) a)
    _ = _ := by rw [pow_add]

end DyadicEvaluation
