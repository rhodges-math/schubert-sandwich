import SchubertSandwich.DyadicEvaluation.Arithmetic.DyadicTruncation
import SchubertSandwich.LinearProgramming.Vectors.Loop
import SchubertSandwich.Encodings.RationalWords

/-!
# Polynomial-time dyadic truncation outputs

One total signed division computes the final dyadic numerator. A linear common width holds the
scaled input, denominator, and output, so two signed words give a polynomial-time dyadic value.
-/

namespace DyadicEvaluation

open Complexity LinearProgramming Encodings

/-- A common signed-word width for dyadic truncation of binary-bounded rational data. -/
def dyadicWidth (a L : ℕ) : ℕ := L + a + 3

/-- The common dyadic truncation width is polynomial-time in unary. -/
theorem dyadicWidth_unary {A L : List Bool → ℕ} (hA : UnaryFn A) (hL : UnaryFn L) :
    UnaryFn fun z => dyadicWidth (A z) (L z) :=
  (hL.add hA).add (UnaryFn.const 3)

private theorem fits_dyadicWidth {a L : ℕ} {v : ℤ} (hv : |v| ≤ (2 : ℤ) ^ (L + a)) :
    Fits (dyadicWidth a L) v := by
  have hpos : (0 : ℤ) < 2 ^ (L + a) := by positivity
  have hv' : |v| < (2 : ℤ) ^ (L + a + 1) := by
    rw [pow_succ]
    linarith
  exact hv'.trans_le (pow_le_pow_right₀ (by norm_num) (by unfold dyadicWidth; omega))

/-- Scaling a binary-bounded numerator by the precision factor fits the common word. -/
theorem dyadicScaledNumerator_fits {p : ℤ} {L : ℕ} (hp : |p| ≤ (2 : ℤ) ^ L) (a : ℕ) :
    Fits (dyadicWidth a L) (p * 2 ^ a) := by
  apply fits_dyadicWidth
  rw [abs_mul, abs_pow, show |(2 : ℤ)| = 2 by norm_num, pow_add]
  exact mul_le_mul_of_nonneg_right hp (pow_nonneg (by norm_num) a)

/-- A binary-bounded input denominator fits the common dyadic truncation word. -/
theorem dyadicInputDenominator_fits {t : ℤ} {L : ℕ} (ht : |t| ≤ (2 : ℤ) ^ L) (a : ℕ) :
    Fits (dyadicWidth a L) t :=
  fits_dyadicWidth (ht.trans (pow_le_pow_right₀ (by norm_num) (by omega)))

/-- The signed dyadic output numerator fits the same linear word width. -/
theorem dyadicNumerator_fits {p : ℤ} {L : ℕ} (hp : |p| ≤ (2 : ℤ) ^ L) (t : ℤ) (a : ℕ) :
    Fits (dyadicWidth a L) (dyadicNumerator p t a) :=
  fits_dyadicWidth (dyadicNumerator_abs_le_two_pow t hp a)

/-- The dyadic power-of-two denominator fits its signed word. -/
theorem dyadicOutputDenominator_fits (a L : ℕ) : Fits (dyadicWidth a L) ((2 : ℤ) ^ a) := by
  apply fits_dyadicWidth
  rw [abs_of_nonneg (pow_nonneg (by norm_num) a)]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The total dyadic numerator is polynomial-time at any adequate common signed-word width. -/
theorem dyadicNumerator_wordFn {A L W : List Bool → ℕ} {P T : List Bool → ℤ}
    (hA : UnaryFn A) (hp : WordFn W P) (ht : WordFn W T)
    (hpbound : ∀ z, |P z| ≤ (2 : ℤ) ^ L z) (htbound : ∀ z, |T z| ≤ (2 : ℤ) ^ L z)
    (hwidth : ∀ z, dyadicWidth (A z) (L z) ≤ W z) :
    WordFn W fun z => dyadicNumerator (P z) (T z) (A z) := by
  have hW := hp.width
  have hpow := (WordFn.const hW 2).pow hA
  exact (hp.mul hpow).tdiv_total ht
    (fun z => (dyadicScaledNumerator_fits (hpbound z) (A z)).mono (hwidth z))
    (fun z => (dyadicInputDenominator_fits (htbound z) (A z)).mono (hwidth z))
    (fun z => by have h := hwidth z; unfold dyadicWidth at h; omega)

/-- A selected dyadic truncation encoded by signed numerator and denominator words. -/
def dyadicWords (p t : ℤ) (a L : ℕ) : List Bool :=
  rationalWords (dyadicWidth a L) (dyadicNumerator p t a) ((2 : ℤ) ^ a)

/-- Decoding the dyadic word pair recovers the rational signed truncation. -/
theorem dyadicWords_value {p : ℤ} {L : ℕ} (hp : |p| ≤ (2 : ℤ) ^ L) (t : ℤ) (a : ℕ) :
    rationalWordValue (dyadicWidth a L) (dyadicWords p t a L) = dyadicTruncation p t a := by
  rw [dyadicWords, rationalWords_value (dyadicNumerator_fits hp t a)
    (dyadicOutputDenominator_fits a L)]
  simp only [dyadicTruncation, Int.cast_pow, Int.cast_ofNat]

/-- Decoded dyadic outputs have strictly less than one binary precision unit of rounding error. -/
theorem dyadicWords_error {p : ℤ} {L : ℕ} (hp : |p| ≤ (2 : ℤ) ^ L)
    (t : ℤ) (ht : 0 < t) (a : ℕ) :
    |(rationalWordValue (dyadicWidth a L) (dyadicWords p t a L) : ℝ) - (p : ℝ) / t| <
      (1 / 2 : ℝ) ^ a := by
  rw [dyadicWords_value hp t a]
  exact dyadicTruncation_error p t ht a

end DyadicEvaluation
