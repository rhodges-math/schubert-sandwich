import SchubertSandwich.RangeAvoidance.UniformCombinedNP
import SchubertSandwich.RangeAvoidance.PostorderSpec

/-! # The unique reverse walk and the omitted expanding-map output -/

namespace RangeAvoidance

open Complexity

/-- The canonical reverse record and the combined record give one unrefuted code for
the failed predecessor, with a polynomial-time omitted-output extractor. -/
theorem reverseWalk_spec (C : List Bool → List Bool) (m : List Bool → ℕ)
    (hC : C ∈ FP) (hm : UnaryFn m)
    (hsize : ∀ input (word : List.Vector Bool (m input)),
      (C (pair input word.val)).length = m input + 1) :
    (∀ input (state bits : List.Vector Bool (m input)),
      (∀ start, iteratedMap (uniformTransition C m input) start ≠ (state, bits)) →
      ∃! code, EncodedReverseValid (uniformTransition C m input) (zeroWord (m input))
        state bits code) ∧
    (∀ input (state bits : List.Vector Bool (m input)) code,
      ¬EncodedReverseValid (uniformTransition C m input) (zeroWord (m input)) state bits code ↔
        ∃ stage, stage < m input + 1 ∧ ∃ candidate,
          EncodedReverseRefutes (uniformTransition C m input) (zeroWord (m input)) state bits code
            stage candidate) ∧
    (∀ input (state bits : List.Vector Bool (m input)) code,
      let c := uniformTransition C m input
      let padding := zeroWord (m input)
      EncodedReverseValid c padding state bits code →
      let record := decodeReverseRecord (m input) code
      record.stop < m input ∧
        (∀ stage < record.stop,
          let output := (record.states.getD stage padding, bits.val.getD stage false)
          let predecessor := record.states.getD (stage + 1) padding
          c predecessor = output ∧
            ∀ earlier, earlier < predecessor → c earlier ≠ output) ∧
        let output := reverseFailurePair padding bits.val record
        ∀ word : List.Vector Bool (m input),
          C (pair input word.val) ≠ output.1.val ++ [output.2]) ∧
    (∀ input, 0 < m input → ∃! code, EncodedCombinedValid (uniformTransition C m input) code) ∧
    ∃ invalid ∈ NP, ∃ omitted ∈ FP,
      (∀ input code, pair input code ∈ invalid ↔
        ¬EncodedCombinedValid (uniformTransition C m input) code) ∧
      ∀ input code, EncodedCombinedValid (uniformTransition C m input) code →
        code.length = combinedRecordLength (m input) ∧
        (omitted (pair input code)).length = m input + 1 ∧
        ∀ word : List.Vector Bool (m input),
          C (pair input word.val) ≠ omitted (pair input code) := by
  refine ⟨?_, ?_, ?_, ?_, combinedInvalidLanguage C m, combinedInvalidLanguage_mem_NP hC hm,
    uniformOmittedOutput m, uniformOmittedOutput_mem_FP hm, ?_, ?_⟩
  · intro input state bits hmiss
    exact existsUnique_encodedReverseRecord (uniformTransition C m input) (zeroWord (m input))
      state bits hmiss
  · intro input state bits code
    exact encodedReverseInvalid_iff_refutation (uniformTransition C m input) (zeroWord (m input))
      state bits code
  · intro input state bits code
    dsimp only
    intro hvalid
    refine ⟨?_, ?_, ?_⟩
    · simpa only [bits.property] using hvalid.2.2
    · intro stage hstage
      let decOutput := @instDecidableEqProd _ Bool
        (bitWordLinearOrder (m input)).toDecidableEq inferInstance
      exact (@leastPreimage_eq_some_iff _ _ _ _ decOutput _ _ _).mp
        (hvalid.2.1.edge stage hstage)
    · exact validReverseRecord_omits_uniform C m input (zeroWord (m input)) state bits _
        (hsize input) hvalid.2
  · intro input hpos
    exact existsUnique_encodedCombinedRecord hpos (uniformTransition C m input)
  · intro input code
    exact combinedInvalidLanguage_pair C m input code
  · intro input code hvalid
    have hlength := uniformOmittedOutput_length m (pair input code)
    exact ⟨hvalid.length, by simpa only [pairFst_pair] using hlength,
      uniformOmittedOutput_pair_omitted input code (hsize input) hvalid⟩

end RangeAvoidance
