import SchubertSandwich.Paper.SignedCoefficientTraceJoin

/-! # Exact correspondence between branch choices and checkpoint certificates -/

noncomputable section

namespace Sandwich

open Encodings SchubertPolynomial

/-- The finite branch alphabet for a validated permutation wire. -/
abbrev InputPathChoices (z : List Bool) (h : ValidPermutationTriple z) :=
  StructurePathChoices (inputPermutation 0 z h) (inputPermutation 1 z h) (inputPermutation 2 z h)

/-- The three finite checkpoint arrays for a validated permutation wire. -/
abbrev InputPathCheckpoints (z : List Bool) (h : ValidPermutationTriple z) :=
  ProductCheckpoints (inputPermutation 0 z h) (inputPermutation 1 z h) (inputPermutation 2 z h)

/-- Each phase of an accepted certificate passes every local check. -/
theorem dividedSignedChecked_phase {negative : Bool} {z bits : List Bool}
    (hc : DividedSignedChecked negative z bits) (word : Fin 3) :
    DividedPhaseChecked word z (dividedPayload word z bits) := by
  fin_cases word
  · exact hc.1
  · exact hc.2.1
  · exact hc.2.2.1

/-- The branch choices are read from the three canonical phase strings. -/
def decodedProductChoices (negative : Bool) (z bits : List Bool)
    (h : ValidPermutationTriple z) (hc : DividedSignedChecked negative z bits) :
    InputPathChoices z h :=
  (decodedDividedChoices 0 z (dividedPayload 0 z bits) h (dividedSignedChecked_phase hc 0),
    decodedDividedChoices 1 z (dividedPayload 1 z bits) h (dividedSignedChecked_phase hc 1),
    decodedDividedChoices 2 z (dividedPayload 2 z bits) h (dividedSignedChecked_phase hc 2))

/-- The three arrays of checkpoint states are read from their allocated fields. -/
def decodedProductCheckpoints (z bits : List Bool) (h : ValidPermutationTriple z) :
    InputPathCheckpoints z h :=
  (decodedDividedTrace 0 z (dividedPayload 0 z bits) h,
    decodedDividedTrace 1 z (dividedPayload 1 z bits) h,
    decodedDividedTrace 2 z (dividedPayload 2 z bits) h)

/-- Local checks and junctions give a valid signed monomial trace for the decoded choices. -/
theorem decodedProductCheckpoints_valid (negative : Bool) (z bits : List Bool)
    (h : ValidPermutationTriple z) (hc : DividedSignedChecked negative z bits) :
    ProductCheckpointsValid
      (inputPermutation 0 z h) (inputPermutation 1 z h) (inputPermutation 2 z h)
      (decodedProductChoices negative z bits h hc) (decodedProductCheckpoints z bits h)
      negative := by
  have hs := dividedSignedChecked_phase hc
  obtain ⟨h₀, h₁, h₂, h₃⟩ := (dividedTraceJunctions_iff negative z bits hs).mp hc.2.2.2
  have ht (word : Fin 3) :=
    decodedDividedTrace_valid word z (dividedPayload word z bits) h (hs word)
  rw [dividedWordLength_eq 0 z h, dividedWordLength_eq 1 z h] at h₂
  rw [dividedWordLength_eq 2 z h] at h₃
  exact ⟨h₀ ▸ ht 0, h₁ ▸ ht 1, h₂ ▸ ht 2, h₃⟩

/-- Concatenate the three canonical checkpoint strings without separators. -/
def encodeProductCheckpoints {z : List Bool} {h : ValidPermutationTriple z}
    (choices : InputPathChoices z h) (trace : InputPathCheckpoints z h) : List Bool :=
  encodeDividedPhase choices.1 trace.1 ++ encodeDividedPhase choices.2.1 trace.2.1 ++
    encodeDividedPhase choices.2.2 trace.2.2

/-- Exact-length accepted strings are fully recovered from the decoded choices and states. -/
theorem encodeProductCheckpoints_recover (negative : Bool) (z bits : List Bool)
    (h : ValidPermutationTriple z) (hc : DividedSignedChecked negative z bits)
    (hlen : bits.length = dividedWitnessLength z) :
    encodeProductCheckpoints (decodedProductChoices negative z bits h hc)
      (decodedProductCheckpoints z bits h) = bits := by
  have hr (word : Fin 3) := decodedDividedPhase_recover word z (dividedPayload word z bits) h
    (dividedSignedChecked_phase hc word)
  have hparts := congrArg₂ List.append (congrArg₂ List.append (hr 0) (hr 1)) (hr 2)
  exact hparts.trans (dividedPayload_concat z bits hlen)

end Sandwich
