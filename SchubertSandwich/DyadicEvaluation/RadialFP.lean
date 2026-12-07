import SchubertSandwich.DyadicEvaluation.RadialIntegers
import SchubertSandwich.DyadicEvaluation.ArctanFP
import SchubertSandwich.Encodings.RationalWords
import Mathlib.Tactic.FinCases

/-!
# Polynomial-time exact radial derivative values

The common radial denominator and its degree-six derivative numerators are computed with signed
integer arithmetic. A two-word output for any derivative order through two decodes to the exact
rational radial derivative value.
-/

namespace DyadicEvaluation

open RationalRotations

open Complexity LinearProgramming Encodings

/-- The quadratic radial denominator is polynomial-time as a signed word. -/
theorem radialBaseDenominator_wordFn {W : List Bool → ℕ} {P T : List Bool → ℤ}
    (hp : WordFn W P) (ht : WordFn W T) :
    WordFn W fun z => radialBaseDenominator (P z) (T z) :=
  ((hp.pow (UnaryFn.const 2)).add (ht.pow (UnaryFn.const 2)))

/-- The common radial derivative denominator is polynomial-time as a signed word. -/
theorem radialCommonDenominator_wordFn {W : List Bool → ℕ} {P T : List Bool → ℤ}
    (hp : WordFn W P) (ht : WordFn W T) :
    WordFn W fun z => radialCommonDenominator (P z) (T z) :=
  (radialBaseDenominator_wordFn hp ht).pow (UnaryFn.const 3)

/-- Every component of the integer radial derivative table is polynomial-time as a signed word. -/
theorem radialNumeratorJet_wordFn (isU : Bool) {W : List Bool → ℕ} {P T : List Bool → ℤ}
    (hp : WordFn W P) (ht : WordFn W T) :
    WordFn W (fun z => (radialNumeratorJet isU (P z) (T z)).value) ∧
      (∀ i, WordFn W fun z => (radialNumeratorJet isU (P z) (T z)).first i) ∧
      (∀ i j, WordFn W fun z => (radialNumeratorJet isU (P z) (T z)).second i j) := by
  have hW := hp.width
  have hp2 := hp.pow (UnaryFn.const 2)
  have ht2 := ht.pow (UnaryFn.const 2)
  have ht3 := ht.pow (UnaryFn.const 3)
  have ht4 := ht.pow (UnaryFn.const 4)
  have hD := radialBaseDenominator_wordFn hp ht
  have hD2 := hD.pow (UnaryFn.const 2)
  cases isU
  · exact ⟨(ht2.sub hp2).mul hD2,
      fun _ => (((WordFn.const hW (-4)).mul hp).mul ht3).mul hD,
      fun _ _ => ((WordFn.const hW 4).mul
        (((WordFn.const hW 3).mul hp2).sub ht2)).mul ht4⟩
  · exact ⟨(((WordFn.const hW 2).mul hp).mul ht).mul hD2,
      fun _ => (((WordFn.const hW 2).mul (ht2.sub hp2)).mul ht2).mul hD,
      fun _ _ => (((WordFn.const hW 4).mul hp).mul
        (hp2.sub ((WordFn.const hW 3).mul ht2))).mul ht3⟩

end DyadicEvaluation
