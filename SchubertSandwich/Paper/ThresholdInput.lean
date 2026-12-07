import SchubertSandwich.Paper.SchubertInput
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Binary inputs for bounded Schubert thresholds

A pair contains the Schubert input and the significant little-endian digits of a
positive threshold. Re-encoding the pair checks its framing and canonical digit block.
-/

namespace Sandwich

open Complexity Encodings

/-- Pair a Schubert input with the canonical significant binary digits of its threshold. -/
def thresholdCode (input : List Bool) (threshold : ℕ) : List Bool :=
  pair input threshold.bits

/-- The Schubert input in the first field of a threshold pair. -/
def thresholdTriple (code : List Bool) : List Bool := pairFst code

/-- The nonnegative integer represented by the second field of a threshold pair. -/
def thresholdValue (code : List Bool) : ℕ := Nat.fromBitsLE (pairSnd code)

/-- A threshold pair has exact framing, canonical digits, and a positive threshold. -/
def ThresholdCodeValid (code : List Bool) : Prop :=
  code = thresholdCode (thresholdTriple code) (thresholdValue code) ∧ 0 < thresholdValue code

/-- Schubert threshold membership, with zero coefficients on malformed triples. -/
def schubertThreshold : Set (List Bool) :=
  {code | ThresholdCodeValid code ∧ thresholdValue code ≤ schubert (thresholdTriple code)}

/-- Restrict the positive threshold to a polynomial in the full pair's input length. -/
def boundedSchubertThreshold (bound : Polynomial ℕ) : Set (List Bool) :=
  {code | code ∈ schubertThreshold ∧ thresholdValue code ≤ bound.eval code.length}

/-- Reading the triple from an encoded pair recovers the whole Schubert input. -/
@[simp] theorem thresholdTriple_code (input : List Bool) (threshold : ℕ) :
    thresholdTriple (thresholdCode input threshold) = input := pairFst_pair _ _

/-- Reading the threshold from an encoded pair recovers its integer value. -/
@[simp] theorem thresholdValue_code (input : List Bool) (threshold : ℕ) :
    thresholdValue (thresholdCode input threshold) = threshold := by
  simp only [thresholdValue, thresholdCode, pairSnd_pair, Nat.fromBitsLE_bits]

/-- Every positive threshold has a valid canonical pair encoding. -/
theorem thresholdCode_valid (input : List Bool) {threshold : ℕ} (h : 0 < threshold) :
    ThresholdCodeValid (thresholdCode input threshold) := by
  simp only [ThresholdCodeValid, thresholdTriple_code, thresholdValue_code, h, and_self]

/-- On encoded pairs the threshold language is precisely the positive coefficient comparison. -/
theorem mem_schubertThreshold_code (input : List Bool) (threshold : ℕ) :
    thresholdCode input threshold ∈ schubertThreshold ↔
      0 < threshold ∧ threshold ≤ schubert input := by
  simp only [schubertThreshold, Set.mem_ofPred_eq, ThresholdCodeValid,
    thresholdTriple_code, thresholdValue_code, true_and]

end Sandwich
