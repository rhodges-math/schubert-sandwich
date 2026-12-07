import SchubertSandwich.DyadicEvaluation.PiFP
import SchubertSandwich.DyadicEvaluation.FullTrigFP
import SchubertSandwich.DyadicEvaluation.Phases

/-!
# Polynomial-time rational unit-circle phases

A rational pi output and an integer phase quotient give the input to bounded-angle
trigonometric evaluation. A polynomial common width contains every integer, and decoding
the polynomial-time output gives the certified full-turn sine or cosine approximation.
-/

namespace DyadicEvaluation

open Complexity LinearProgramming Encodings

/-- The integer numerator of the rational full-turn angle used by phase evaluation. -/
def phaseInputNumerator (p : ℤ) (a : ℕ) : ℤ := 2 * piNumerator (a + 8) * p

/-- The positive integer denominator of the rational full-turn angle. -/
def phaseInputDenominator (t a : ℕ) : ℕ := piDenominator (a + 8) * t

/-- A quadratic bit budget for the rational angle's numerator and denominator. -/
def phaseBitBudget (a L : ℕ) : ℕ := 512 * (a + L + 14) ^ 2

/-- The common output word width for phase evaluation. -/
def phaseWordWidth (a L : ℕ) : ℕ := fullTrigWidth (a + 11) (phaseBitBudget a L)

/-- A defined input quotient gives a positive rational-angle denominator. -/
theorem phaseInputDenominator_pos {t : ℕ} (ht : 0 < t) (a : ℕ) :
    0 < phaseInputDenominator t a := Nat.mul_pos (piDenominator_pos _) ht

/-- The rational angle's numerator fits its quadratic bit budget. -/
theorem phaseInputNumerator_abs_le {p : ℤ} {L : ℕ} (hp : |p| ≤ (2 : ℤ) ^ L) (a : ℕ) :
    |phaseInputNumerator p a| ≤ (2 : ℤ) ^ phaseBitBudget a L := by
  have hpi := piNumerator_abs_le_two_pow (a + 8)
  have hexp : 1 + 256 * (a + 8 + 1) ^ 2 + L ≤ phaseBitBudget a L := by
    unfold phaseBitBudget
    nlinarith only [Nat.zero_le a, Nat.zero_le L, Nat.zero_le (a ^ 2),
      Nat.zero_le (L ^ 2), Nat.zero_le (a * L)]
  calc
    |phaseInputNumerator p a| = 2 * |piNumerator (a + 8)| * |p| := by
      norm_num [phaseInputNumerator, abs_mul]
    _ ≤ 2 * (2 : ℤ) ^ (256 * (a + 8 + 1) ^ 2) * (2 : ℤ) ^ L := by gcongr
    _ = (2 : ℤ) ^ (1 + 256 * (a + 8 + 1) ^ 2 + L) := by
      rw [pow_add, pow_add, pow_one]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hexp

/-- The rational angle's denominator fits its quadratic bit budget. -/
theorem phaseInputDenominator_le {t L : ℕ} (ht : t ≤ 2 ^ L) (a : ℕ) :
    phaseInputDenominator t a ≤ 2 ^ phaseBitBudget a L := by
  have hpi := piDenominator_le_two_pow (a + 8)
  have hexp : 64 * (a + 8 + 1) ^ 2 + L ≤ phaseBitBudget a L := by
    unfold phaseBitBudget
    nlinarith only [Nat.zero_le a, Nat.zero_le L, Nat.zero_le (a ^ 2),
      Nat.zero_le (L ^ 2), Nat.zero_le (a * L)]
  calc
    phaseInputDenominator t a ≤ 2 ^ (64 * (a + 8 + 1) ^ 2) * 2 ^ L :=
      Nat.mul_le_mul hpi ht
    _ = 2 ^ (64 * (a + 8 + 1) ^ 2 + L) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp

/-- The integer rational-angle data represent the pi-based full-turn angle. -/
theorem phaseInput_value (p : ℤ) {t : ℕ} (ht : 0 < t) (a : ℕ) :
    (phaseInputNumerator p a : ℚ) / phaseInputDenominator t a =
      2 * piDyadicApprox (a + 3) * ((p : ℚ) / t) := by
  have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ht
  have hd : (piDenominator (a + 8) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (piDenominator_pos (a + 8))
  rw [piDyadicApprox, show a + 3 + 5 = a + 8 by omega, ← piNumerator_div_denominator]
  push_cast [phaseInputNumerator, phaseInputDenominator]
  field_simp

/-- The rational-angle bit budget is computable in polynomial time in unary. -/
theorem phaseBitBudget_unary {A L : List Bool → ℕ} (hA : UnaryFn A) (hL : UnaryFn L) :
    UnaryFn fun z => phaseBitBudget (A z) (L z) := by
  have hs := (hA.add hL).add (UnaryFn.const 14)
  exact ((UnaryFn.const 512).mul (hs.mul hs)).of_eq fun z => by
    rw [phaseBitBudget, pow_two]

/-- The common phase word width is computable in polynomial time in unary. -/
theorem phaseWordWidth_unary {A L : List Bool → ℕ} (hA : UnaryFn A) (hL : UnaryFn L) :
    UnaryFn fun z => phaseWordWidth (A z) (L z) :=
  fullTrigWidth_unary (hA.add (UnaryFn.const 11)) (phaseBitBudget_unary hA hL)


/-- The rational angle numerator is polynomial-time at the common phase word width. -/
theorem phaseInputNumerator_wordFn {A W : List Bool → ℕ} {P : List Bool → ℤ}
    (hA : UnaryFn A) (hW : UnaryFn W) (hp : WordFn W P)
    (hwidth : ∀ z, arctanWidth (A z + 8) ≤ W z) :
    WordFn W fun z => phaseInputNumerator (P z) (A z) := by
  have hpi := piNumerator_wordFn (hA.add (UnaryFn.const 8)) hW
    hwidth
  exact ((WordFn.const hW 2).mul hpi).mul hp

/-- The rational angle denominator is polynomial-time at the common phase word width. -/
theorem phaseInputDenominator_wordFn {A T W : List Bool → ℕ}
    (hA : UnaryFn A) (hW : UnaryFn W)
    (ht : WordFn W fun z => (T z : ℤ)) :
    WordFn W fun z =>
      (phaseInputDenominator (T z) (A z) : ℤ) := by
  have hpi := piDenominator_wordFn (hA.add (UnaryFn.const 8)) hW
  exact (hpi.mul ht).of_eq fun z => by simp only [phaseInputDenominator, Nat.cast_mul]

/-- The integer sine or cosine numerator of the full-turn phase approximation. -/
def phaseNumerator (isSin : Bool) (p : ℤ) (t a : ℕ) : ℤ :=
  fullTrigNumerator isSin (phaseInputNumerator p a) (phaseInputDenominator t a) (a + 11)

/-- The common positive denominator of the full-turn phase approximation. -/
def phaseDenominator (t a : ℕ) : ℕ :=
  fullTrigDenominator (phaseInputDenominator t a) (a + 11)

/-- A nonzero input denominator gives a positive phase denominator. -/
theorem phaseDenominator_pos {t : ℕ} (ht : 0 < t) (a : ℕ) :
    0 < phaseDenominator t a :=
  fullTrigDenominator_pos (phaseInputDenominator_pos ht a) (a + 11)

/-- Dividing phase integers recovers the rational phase evaluator. -/
theorem phaseNumerator_div_denominator (isSin : Bool) (p : ℤ) {t : ℕ}
    (ht : 0 < t) (a : ℕ) :
    (phaseNumerator isSin p t a : ℚ) / phaseDenominator t a =
      if isSin then (phaseApprox ((p : ℚ) / t) a).1 else
        (phaseApprox ((p : ℚ) / t) a).2 := by
  have h := fullTrigNumerator_div_denominator isSin (phaseInputNumerator p a)
    (phaseInputDenominator_pos ht a) (a + 2)
  rw [phaseInput_value p ht a] at h
  exact h

/-- The phase numerator has a polynomial binary-length bound. -/
theorem phaseNumerator_abs_le (isSin : Bool) {p : ℤ} {t L : ℕ}
    (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L) (a : ℕ) :
    |phaseNumerator isSin p t a| ≤ (2 : ℤ) ^ phaseWordWidth a L := by
  refine (fullTrigNumerator_abs_le_two_pow isSin (phaseInputNumerator_abs_le hp a)
    (phaseInputDenominator_le ht a) (a + 11)).trans ?_
  apply pow_le_pow_right₀ (by norm_num)
  unfold phaseWordWidth fullTrigWidth arctanWidth
  omega

/-- The phase denominator has the same polynomial binary-length bound. -/
theorem phaseDenominator_le {t L : ℕ} (ht : t ≤ 2 ^ L) (a : ℕ) :
    phaseDenominator t a ≤ 2 ^ phaseWordWidth a L := by
  refine (fullTrigDenominator_le_two_pow (phaseInputDenominator_le ht a)
    (a + 11)).trans ?_
  apply Nat.pow_le_pow_right (by decide)
  unfold phaseWordWidth fullTrigWidth arctanWidth
  omega

/-- The phase numerator is polynomial-time at any adequate common word width. -/
theorem phaseNumerator_wordFn (isSin : Bool) {A T W : List Bool → ℕ}
    {P : List Bool → ℤ} (hA : UnaryFn A) (hW : UnaryFn W) (hp : WordFn W P)
    (ht : WordFn W fun z => (T z : ℤ))
    (hwidth : ∀ z, arctanWidth (A z + 11) ≤ W z) :
    WordFn W fun z => phaseNumerator isSin (P z) (T z) (A z) :=
  fullTrigNumerator_wordFn isSin (hA.add (UnaryFn.const 11)) hW
    (phaseInputNumerator_wordFn hA hW hp fun z =>
      (arctanWidth_mono (by omega : A z + 8 ≤ A z + 11)).trans (hwidth z))
    (phaseInputDenominator_wordFn hA hW ht) hwidth

/-- The common phase denominator is polynomial-time as a signed word. -/
theorem phaseDenominator_wordFn {A T W : List Bool → ℕ} (hA : UnaryFn A)
    (hW : UnaryFn W) (ht : WordFn W fun z => (T z : ℤ)) :
    WordFn W fun z => (phaseDenominator (T z) (A z) : ℤ) :=
  fullTrigDenominator_wordFn (hA.add (UnaryFn.const 11)) hW
    (phaseInputDenominator_wordFn hA hW ht)

end DyadicEvaluation
