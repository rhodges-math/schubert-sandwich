import SchubertSandwich.DyadicEvaluation.IntegerDoubling
import SchubertSandwich.DyadicEvaluation.TrigFP

/-!
# Polynomial-time trigonometric evaluation on bounded angles

Four polynomial double-angle steps extend the rational Taylor algorithms from the half-unit
interval to bounded angles. The common integer denominator and both numerators have a
quadratic signed-word budget, and decoding recovers the certified rational approximation.
-/

namespace DyadicEvaluation

open Complexity LinearProgramming Encodings

/-- A fixed number of double-angle steps is polynomial-time on signed integer words. -/
theorem doubleAngles_wordFn (k : ℕ) {W : List Bool → ℕ} {S C : List Bool → ℤ}
    (hs : WordFn W S) (hc : WordFn W C) :
    WordFn W (fun z => (doubleAngles k (S z, C z)).1) ∧
      WordFn W (fun z => (doubleAngles k (S z, C z)).2) := by
  induction k with
  | zero => exact ⟨hs, hc⟩
  | succ k ih =>
    refine ⟨((WordFn.const hs.width 2).mul ih.1).mul ih.2, ?_⟩
    exact ((ih.2.mul ih.2).sub (ih.1.mul ih.1)).of_eq fun z => by
      simp only [doubleAngles, doubleAngle, pow_two]

/-- A shared signed-word width for bounded-angle rational sine and cosine outputs. -/
def fullTrigWidth (m L : ℕ) : ℕ := arctanWidth (8 * (m + L + 4) + 7)


/-- The common full-angle word width is computable in polynomial time in unary. -/
theorem fullTrigWidth_unary {M L : List Bool → ℕ} (hM : UnaryFn M) (hL : UnaryFn L) :
    UnaryFn fun z => fullTrigWidth (M z) (L z) :=
  arctanWidth_unary (((UnaryFn.const 8).mul ((hM.add hL).add (UnaryFn.const 4))).add
    (UnaryFn.const 7))

/-- The doubled integer numerator is polynomial-time at any sufficiently large common width. -/
theorem fullTrigNumerator_wordFn (isSin : Bool) {M T W : List Bool → ℕ}
    {P : List Bool → ℤ} (hM : UnaryFn M) (hW : UnaryFn W) (hP : WordFn W P)
    (hT : WordFn W fun z => (T z : ℤ)) (hwidth : ∀ z, arctanWidth (M z) ≤ W z) :
    WordFn W fun z => fullTrigNumerator isSin (P z) (T z) (M z) := by
  have ht16 : WordFn W fun z => ((16 * T z : ℕ) : ℤ) :=
    ((WordFn.const hW 16).mul hT).of_eq fun z => by simp only [Nat.cast_mul, Nat.cast_ofNat]
  have hs := trigNumerator_wordFn true hM hW hP ht16 hwidth
  have hc := trigNumerator_wordFn false hM hW hP ht16 hwidth
  have h := doubleAngles_wordFn 4 hs hc
  cases isSin
  · exact h.2
  · exact h.1

/-- The powered common denominator is polynomial-time as a signed integer word. -/
theorem fullTrigDenominator_wordFn {M T W : List Bool → ℕ} (hM : UnaryFn M)
    (hW : UnaryFn W) (hT : WordFn W fun z => (T z : ℤ)) :
    WordFn W fun z => (fullTrigDenominator (T z) (M z) : ℤ) := by
  have ht16 : WordFn W fun z => ((16 * T z : ℕ) : ℤ) :=
    ((WordFn.const hW 16).mul hT).of_eq fun z => by simp only [Nat.cast_mul, Nat.cast_ofNat]
  have hd := arctanDenominator_wordFn hM hW ht16
  exact (hd.pow (UnaryFn.const 16)).of_eq fun z => by
    simp only [fullTrigDenominator, Nat.cast_pow]

end DyadicEvaluation
