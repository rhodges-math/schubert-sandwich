import SchubertSandwich.RangeAvoidance.UniformCombinedFP

/-! # Deterministic format checks for first-failure records -/

namespace RangeAvoidance

open Complexity

/-- The fields and padding of a tree record and a reverse record, before testing
the labels of completed vertices or the predecessor equations. -/
def CombinedRecordFormat (m : ℕ) (code : List Bool) : Prop :=
  let H := 2 * m + 1
  let record := decodeCombinedRecord m code
  CanonicalFailureCode m H (code.take (failureRecordLength m H)) ∧
    record.1.address.length < H ∧
    CanonicalReverseCode m (code.drop (failureRecordLength m H)) ∧
    ReverseRecordShape (zeroWord m) record.1.leftRoot record.1.rightRoot.val record.2

/-- A valid record has the required internal stop address and canonical padding. -/
theorem EncodedCombinedValid.format {m : ℕ}
    {c : List.Vector Bool m → List.Vector Bool m × Bool} {code : List Bool}
    (h : EncodedCombinedValid c code) : CombinedRecordFormat m code :=
  ⟨h.1.1, (FailureRecord.Valid.shape _ _ _ h.1.2).1, h.2.1,
    h.2.2.1.length, h.2.2.2, h.2.2.1.initial, fun i _ hi => h.2.2.1.padded i hi⟩

/-- Both records can be checked for the required format in deterministic polynomial time. -/
theorem combinedRecordFormat_fpPred {m : List Bool → ℕ} (hm : UnaryFn m) :
    FPPred fun query => CombinedRecordFormat (m (pairFst query)) (pairSnd query) := by
  have hw := hm.comp pairFst_mem_FP
  have hh := ((UnaryFn.const 2).mul hw).add (UnaryFn.const 1)
  have ht := combinedTreeBits_mem_FP hm
  have hr := combinedReverseBits_mem_FP hm
  have htree := canonicalFailureCode_fpPred hw hh ht
  have hdepth := FPPred.lt (UnaryFn.length (failureAddress_mem_FP hh ht)) hh
  have hreverse := canonicalReverseCode_fpPred hw hr
  let left query := failureRootSlot (m (pairFst query)) (2 * m (pairFst query) + 1)
    (combinedTreeBits m query) 0
  let right query := failureRootSlot (m (pairFst query)) (2 * m (pairFst query) + 1)
    (combinedTreeBits m query) 1
  have hshape := reverseRecordShape_fpPred (bits := fun query => (right query).val)
    hw (zeroWord_mem_FP hw) (combinedChild_mem_FP hm false) hr
    (fun query => (zeroWord (m (pairFst query))).property)
    (fun query => (left query).property) (fun query => (right query).property)
  exact htree.and (hdepth.and (hreverse.and hshape))

end RangeAvoidance
