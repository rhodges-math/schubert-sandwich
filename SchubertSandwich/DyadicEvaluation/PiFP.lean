import SchubertSandwich.DyadicEvaluation.ArctanFP
import SchubertSandwich.Encodings.RationalWords

/-!
# Polynomial-time rational approximation to pi

The Machin combination has a common integer numerator and positive denominator. Both fit in
quadratic-width signed words and are computed in polynomial time from a unary precision input.
Decoding the output gives a rational number with the specified binary error bound.
-/

namespace DyadicEvaluation

open Complexity LinearProgramming Encodings

/-- The common integer numerator of the rational Machin approximation. -/
def piNumerator (m : ℕ) : ℤ :=
  16 * arctanNumerator 5 m * arctanDenominator 239 m -
    4 * arctanNumerator 239 m * arctanDenominator 5 m

/-- The common positive integer denominator of the rational Machin approximation. -/
def piDenominator (m : ℕ) : ℕ := arctanDenominator 5 m * arctanDenominator 239 m

/-- The common denominator of the Machin approximation is positive. -/
theorem piDenominator_pos (m : ℕ) : 0 < piDenominator m :=
  Nat.mul_pos (arctanDenominator_pos (by decide) m) (arctanDenominator_pos (by decide) m)

/-- The common numerator divided by its denominator is the rational Machin approximation. -/
theorem piNumerator_div_denominator (m : ℕ) :
    (piNumerator m : ℚ) / piDenominator m = piApprox m := by
  have h5 : (arctanDenominator 5 m : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (arctanDenominator_pos (by decide : 0 < 5) m)
  have h239 : (arctanDenominator 239 m : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (arctanDenominator_pos (by decide : 0 < 239) m)
  have ha5 := arctanNumerator_div_denominator (by decide : 0 < 5) m
  have ha239 := arctanNumerator_div_denominator (by decide : 0 < 239) m
  norm_num only [Nat.cast_ofNat] at ha5 ha239
  rw [piApprox, ← ha5, ← ha239]
  push_cast [piNumerator, piDenominator]
  field_simp

/-- The common Machin denominator has a quadratic binary-length bound. -/
theorem piDenominator_le_two_pow (m : ℕ) :
    piDenominator m ≤ 2 ^ (64 * (m + 1) ^ 2) := by
  have h5 := arctanDenominator_le_two_pow (by decide : 5 ≤ 256) m
  have h239 := arctanDenominator_le_two_pow (by decide : 239 ≤ 256) m
  calc
    piDenominator m ≤ 2 ^ (32 * (m + 1) ^ 2) * 2 ^ (32 * (m + 1) ^ 2) :=
      Nat.mul_le_mul h5 h239
    _ = 2 ^ (64 * (m + 1) ^ 2) := by rw [← pow_add]; congr 1; ring

/-- The common Machin numerator has a quadratic binary-length bound. -/
theorem piNumerator_abs_le_two_pow (m : ℕ) :
    |piNumerator m| ≤ (2 : ℤ) ^ (256 * (m + 1) ^ 2) := by
  have hn5 := arctanNumerator_abs_le_two_pow (by decide : 1 ≤ 5) (by decide : 5 ≤ 256) m
  have hn239 := arctanNumerator_abs_le_two_pow (by decide : 1 ≤ 239)
    (by decide : 239 ≤ 256) m
  have hd5 : (arctanDenominator 5 m : ℤ) ≤ (2 : ℤ) ^ (32 * (m + 1) ^ 2) := by
    exact_mod_cast arctanDenominator_le_two_pow (by decide : 5 ≤ 256) m
  have hd239 : (arctanDenominator 239 m : ℤ) ≤ (2 : ℤ) ^ (32 * (m + 1) ^ 2) := by
    exact_mod_cast arctanDenominator_le_two_pow (by decide : 239 ≤ 256) m
  have ht5 := mul_le_mul hn5 hd239 (Nat.cast_nonneg (arctanDenominator 239 m))
    (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) _)
  have ht239 := mul_le_mul hn239 hd5 (Nat.cast_nonneg (arctanDenominator 5 m))
    (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) _)
  have hn : |piNumerator m| ≤ 20 * (2 : ℤ) ^ (96 * (m + 1) ^ 2) := by
    have h := abs_sub (16 * arctanNumerator 5 m * arctanDenominator 239 m)
      (4 * arctanNumerator 239 m * arctanDenominator 5 m)
    have hp : (2 : ℤ) ^ (64 * (m + 1) ^ 2) * 2 ^ (32 * (m + 1) ^ 2) =
        2 ^ (96 * (m + 1) ^ 2) := by rw [← pow_add]; congr 1; ring
    norm_num only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ)
      (arctanDenominator 239 m)), abs_of_nonneg (Nat.cast_nonneg (α := ℤ)
      (arctanDenominator 5 m))] at h
    rw [hp] at ht5 ht239
    exact h.trans (by nlinarith)
  calc
    |piNumerator m| ≤ 20 * (2 : ℤ) ^ (96 * (m + 1) ^ 2) := hn
    _ ≤ (2 : ℤ) ^ 5 * (2 : ℤ) ^ (96 * (m + 1) ^ 2) :=
      mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by norm_num) _)
    _ = (2 : ℤ) ^ (5 + 96 * (m + 1) ^ 2) := by rw [pow_add]
    _ ≤ (2 : ℤ) ^ (256 * (m + 1) ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (by
        have hsq : 0 < (m + 1) ^ 2 := Nat.pow_pos (by omega)
        omega)

/-- The integer Machin numerator is polynomial-time as a sufficiently wide signed word. -/
theorem piNumerator_wordFn {M W : List Bool → ℕ} (hM : UnaryFn M) (hW : UnaryFn W)
    (hwidth : ∀ z, arctanWidth (M z) ≤ W z) : WordFn W fun z => piNumerator (M z) := by
  have hn5 := arctanNumerator_wordFn hM hW hwidth 5
  have hn239 := arctanNumerator_wordFn hM hW hwidth 239
  have hd5 := arctanDenominator_wordFn (T := fun _ => 5) hM hW (WordFn.const hW 5)
  have hd239 := arctanDenominator_wordFn (T := fun _ => 239) hM hW (WordFn.const hW 239)
  exact (((WordFn.const hW 16).mul hn5).mul hd239).sub
    (((WordFn.const hW 4).mul hn239).mul hd5)

/-- The integer Machin denominator is polynomial-time as a signed word. -/
theorem piDenominator_wordFn {M W : List Bool → ℕ} (hM : UnaryFn M) (hW : UnaryFn W) :
    WordFn W fun z => (piDenominator (M z) : ℤ) := by
  have hd5 := arctanDenominator_wordFn (T := fun _ => 5) hM hW (WordFn.const hW 5)
  have hd239 := arctanDenominator_wordFn (T := fun _ => 239) hM hW (WordFn.const hW 239)
  have h := hd5.mul hd239
  exact h.of_eq fun z => by simp only [piDenominator, Nat.cast_mul]

end DyadicEvaluation
