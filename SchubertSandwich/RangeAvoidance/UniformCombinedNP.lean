import SchubertSandwich.RangeAvoidance.UniformCombinedFP
import SchubertSandwich.RangeAvoidance.UniformTreeNP
import SchubertSandwich.RelativizedClasses.CertificateUnion

/-!
# The combined record's uniform NP invalidity language

Invalidity is the union of first-tree-record invalidity and the failed reverse-walk invalidity at
its decoded child roots. Both have bounded certificates, and the fixed wire is unique.
-/

namespace RangeAvoidance

open Complexity
open LinearProgramming

/-- A paired query is in this language exactly when its combined record is invalid. -/
def combinedInvalidLanguage (C : List Bool → List Bool) (m : List Bool → ℕ) : Language :=
  {query | ¬EncodedCombinedValid (uniformTransition C m (pairFst query)) (pairSnd query)}

/-- The two local invalidity languages are exactly the invalidity of the combined wire. -/
theorem combinedInvalidLanguage_eq_union (C : List Bool → List Bool) (m : List Bool → ℕ) :
    combinedInvalidLanguage C m =
      failureInvalidLanguage C m pairFst (combinedTreeBits m) ∪
      reverseInvalidLanguage C m pairFst
        (fun query => (failureRootSlot (m (pairFst query)) (2 * m (pairFst query) + 1)
          (combinedTreeBits m query) 0).val)
        (fun query => (failureRootSlot (m (pairFst query)) (2 * m (pairFst query) + 1)
          (combinedTreeBits m query) 1).val) (combinedReverseBits m) := by
  ext query
  have hnorm (i : ℕ) :
      (⟨fitTo (m (pairFst query))
          (failureRootSlot (m (pairFst query)) (2 * m (pairFst query) + 1)
            (combinedTreeBits m query) i).val, length_fitTo _ _⟩ :
          List.Vector Bool (m (pairFst query))) =
        failureRootSlot (m (pairFst query)) (2 * m (pairFst query) + 1)
          (combinedTreeBits m query) i := by
    apply List.Vector.toList_injective
    exact fitTo_of_length (failureRootSlot _ _ _ _).property
  change ¬(_ ∧ _) ↔ (¬_ ∨ ¬_)
  change ¬(EncodedFailureValid (iteratedMap (uniformTransition C m (pairFst query)))
      (combinedTreeBits m query) ∧ EncodedReverseValid (uniformTransition C m (pairFst query))
      (zeroWord (m (pairFst query)))
      (failureRootSlot (m (pairFst query)) (2 * m (pairFst query) + 1)
        (combinedTreeBits m query) 0)
      (failureRootSlot (m (pairFst query)) (2 * m (pairFst query) + 1)
        (combinedTreeBits m query) 1) (combinedReverseBits m query)) ↔ _
  rw [hnorm 0, hnorm 1]
  exact not_and_or

/-- The combined invalidity oracle has polynomial certificates and deterministic checks. -/
theorem combinedInvalid_mem_polyExistsClass_P {C : List Bool → List Bool}
    {m : List Bool → ℕ} (hC : C ∈ FP) (hm : UnaryFn m) :
    combinedInvalidLanguage C m ∈ polyExistsClass P := by
  rw [combinedInvalidLanguage_eq_union]
  exact RelativizedClasses.polyExistsClass_P_union
    (failureInvalid_mem_polyExistsClass_P hC hm pairFst_mem_FP
      (combinedTreeBits_mem_FP hm))
    (reverseInvalid_mem_polyExistsClass_P hC hm pairFst_mem_FP
      (combinedChild_mem_FP hm false) (combinedChild_mem_FP hm true)
      (combinedReverseBits_mem_FP hm))

/-- The combined invalidity language belongs to the original machine-defined class NP. -/
theorem combinedInvalidLanguage_mem_NP {C : List Bool → List Bool}
    {m : List Bool → ℕ} (hC : C ∈ FP) (hm : UnaryFn m) :
    combinedInvalidLanguage C m ∈ NP :=
  RelativizedClasses.polyExistsClass_P_subset_NP
    (combinedInvalid_mem_polyExistsClass_P hC hm)

/-- A paired query asks precisely whether its natural combined record is invalid. -/
theorem combinedInvalidLanguage_pair (C : List Bool → List Bool) (m : List Bool → ℕ)
    (input code : List Bool) :
    pair input code ∈ combinedInvalidLanguage C m ↔
      ¬EncodedCombinedValid (uniformTransition C m input) code := by
  exact eq_iff_iff.mp (congrArg₂
    (fun x bits => ¬EncodedCombinedValid (uniformTransition C m x) bits)
    (pairFst_pair input code) (pairSnd_pair input code))

/-- At every positive input width there is exactly one negative answer among all record wires. -/
theorem existsUnique_uniformRecord (C : List Bool → List Bool) (m : List Bool → ℕ)
    (input : List Bool) (hm : 0 < m input) :
    ∃! code, pair input code ∉ combinedInvalidLanguage C m := by
  simpa only [combinedInvalidLanguage_pair, not_not] using
    existsUnique_encodedCombinedRecord hm (uniformTransition C m input)

end RangeAvoidance
