import SchubertSandwich.Encodings.FixedFields

/-!
# Polynomial-time unsigned fixed-field outputs

Unsigned fields may contain exponentially large values. They are read directly into binary
working words, without expanding their values into unary strings.
-/

namespace Encodings

open Complexity LinearProgramming

/-- An unsigned field can be written at any larger polynomial working width. -/
theorem fixedFieldValue_wordFn {W V I : List Bool → ℕ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hV : UnaryFn V) (hI : UnaryFn I) (hX : X ∈ FP)
    (hwidth : ∀ z, W z ≤ V z) :
    WordFn V fun z => (fixedFieldValue (W z) (X z) (I z) : ℤ) := by
  apply mem_FP_of_eq (fitTo_mem_FP hV (blockOf_mem_FP hW hX hI))
  intro z
  exact fitTo_unsigned_word _ _ (by rw [length_blockOf]; exact hwidth z)

/-- The odd numerator of a dyadic field center is polynomial-time in binary. -/
theorem fixedFieldCenterNumerator_wordFn {W V I : List Bool → ℕ}
    {X : List Bool → List Bool} (hW : UnaryFn W) (hV : UnaryFn V) (hI : UnaryFn I)
    (hX : X ∈ FP) (hwidth : ∀ z, W z ≤ V z) :
    WordFn V fun z => 2 * (fixedFieldValue (W z) (X z) (I z) : ℤ) + 1 :=
  ((WordFn.const hV 2).mul (fixedFieldValue_wordFn hW hV hI hX hwidth)).add (WordFn.const hV 1)

/-- The common dyadic field-center denominator is polynomial-time in binary. -/
theorem fixedFieldCenterDenominator_wordFn {W V : List Bool → ℕ}
    (hW : UnaryFn W) (hV : UnaryFn V) :
    WordFn V fun z => (2 : ℤ) ^ (W z + 1) := by
  simpa only [one_mul] using (WordFn.const hV 1).mul_pow (hW.add (UnaryFn.const 1))

end Encodings
