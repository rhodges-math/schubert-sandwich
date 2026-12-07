import SchubertSandwich.RangeAvoidance.UniformIteration
import SchubertSandwich.RangeAvoidance.Refutation

/-!
# Bitstring semantics of the uniform iterated map

The normalized finite transition agrees with a length-correct expanding program. Concatenating its
state prefix and emitted bit is injective, so reverse-record exclusions give omitted program
outputs.
-/

namespace RangeAvoidance

open Complexity
open LinearProgramming

/-- The uniform bitstring iteration is the serialization of its two finite output blocks. -/
theorem uniformIteratedMap_eq (C : List Bool → List Bool) (m : List Bool → ℕ)
    (code : List Bool) :
    uniformIteratedMap C m code =
      let output := iteratedMap (uniformTransition C m (pairFst code)) (initialWord m code)
      output.1.val ++ output.2.val := by
  unfold uniformIteratedMap
  rw [uniformIteration_state]
  simp only [pairFst_pair, pairSnd_pair]
  rfl

/-- Matching decoded input and source fields identifies the finite iterated map at that input. -/
theorem uniformIteratedMap_of_fields (C : List Bool → List Bool) (m : List Bool → ℕ)
    (code input : List Bool) (word : List.Vector Bool (m input))
    (hinput : pairFst code = input) (hword : pairSnd code = word.val) :
    uniformIteratedMap C m code =
      let output := iteratedMap (uniformTransition C m input) word
      output.1.val ++ output.2.val := by
  subst input
  rw [uniformIteratedMap_eq]
  have hstart : initialWord m code = word := by
    apply List.Vector.toList_injective
    change fitTo (m (pairFst code)) (pairSnd code) = word.val
    rw [hword]
    exact fitTo_of_length word.property
  rw [hstart]

/-- A paired exact-width source word computes the unmodified finite iterated map. -/
theorem uniformIteratedMap_pair (C : List Bool → List Bool) (m : List Bool → ℕ)
    (input : List Bool) (word : List.Vector Bool (m input)) :
    uniformIteratedMap C m (pair input word.val) =
      let output := iteratedMap (uniformTransition C m input) word
      output.1.val ++ output.2.val :=
  uniformIteratedMap_of_fields C m _ input word (pairFst_pair _ _) (pairSnd_pair _ _)

/-- A length-correct expansion is unchanged by splitting into its state prefix and last bit. -/
theorem uniformTransition_output (C : List Bool → List Bool) (m : List Bool → ℕ)
    (input : List Bool) (word : List.Vector Bool (m input))
    (houtput : (C (pair input word.val)).length = m input + 1) :
    (uniformTransition C m input word).1.val ++ [(uniformTransition C m input word).2] =
      C (pair input word.val) := by
  have hindex : m input < (C (pair input word.val)).length := by omega
  dsimp only [uniformTransition]
  rw [fitTo, List.take_append_of_le_length (by omega), List.getElem?_eq_getElem hindex,
    Option.getD_some, List.take_append_getElem hindex]
  rw [← houtput, List.take_length]

/-- A fixed-width state followed by one bit has a unique pair of components. -/
theorem expandingPair_injective (m : ℕ) :
    Function.Injective (fun output : List.Vector Bool m × Bool => output.1.val ++ [output.2]) := by
  intro first second h
  have hlength : first.1.val.length = second.1.val.length :=
    first.1.property.trans second.1.property.symm
  apply Prod.ext
  · exact Subtype.ext (List.append_inj_left h hlength)
  · exact List.singleton_inj.mp (List.append_inj_right h hlength)

/-- Two fixed-width word labels have a unique concatenated bitstring representation. -/
theorem wordPair_injective (m : ℕ) :
    Function.Injective (fun output : List.Vector Bool m × List.Vector Bool m =>
      output.1.val ++ output.2.val) := by
  intro first second h
  have hlength : first.1.val.length = second.1.val.length :=
    first.1.property.trans second.1.property.symm
  exact Prod.ext (Subtype.ext (List.append_inj_left h hlength))
    (Subtype.ext (List.append_inj_right h hlength))

/-- Serializing both finite iterated output words is uniform polynomial-time. -/
theorem iteratedMap_mem_FP {C input source : List Bool → List Bool} {m : List Bool → ℕ}
    (hC : C ∈ FP) (hm : UnaryFn m) (hinput : input ∈ FP) (hsource : source ∈ FP)
    (hsourceLength : ∀ z, (source z).length = m (input z)) :
    (fun z =>
      let output := iteratedMap (uniformTransition C m (input z))
        (⟨source z, hsourceLength z⟩ : List.Vector Bool (m (input z)))
      output.1.val ++ output.2.val) ∈ FP := by
  apply mem_FP_of_eq (mem_FP_comp (mem_FP_pair hinput hsource) (uniformIteratedMap_mem_FP hC hm))
  intro z
  exact uniformIteratedMap_pair C m (input z) ⟨source z, hsourceLength z⟩

/-- An omitted finite transition pair gives an omitted bitstring output
of a length-correct program. -/
theorem uniformTransition_omitted (C : List Bool → List Bool) (m : List Bool → ℕ)
    (input : List Bool) (output : List.Vector Bool (m input) × Bool)
    (houtput : ∀ word : List.Vector Bool (m input),
      (C (pair input word.val)).length = m input + 1)
    (homitted : ∀ word, uniformTransition C m input word ≠ output) :
    ∀ word : List.Vector Bool (m input), C (pair input word.val) ≠ output.1.val ++ [output.2] := by
  intro word hword
  apply homitted word
  apply expandingPair_injective
  exact (uniformTransition_output C m input word (houtput word)).trans hword

/-- A valid reverse failure record decodes an omitted output of the uniform program. -/
theorem validReverseRecord_omits_uniform (C : List Bool → List Bool) (m : List Bool → ℕ)
    (input : List Bool) (padding state bits : List.Vector Bool (m input))
    (record : ReverseWalkRecord (List.Vector Bool (m input)))
    (houtput : ∀ word : List.Vector Bool (m input),
      (C (pair input word.val)).length = m input + 1)
    (hrecord : ValidReverseRecord (uniformTransition C m input) padding state bits.val record) :
    let output := reverseFailurePair padding bits.val record
    ∀ word : List.Vector Bool (m input), C (pair input word.val) ≠ output.1.val ++ [output.2] :=
  uniformTransition_omitted C m input _ houtput hrecord.omitted

end RangeAvoidance
