import SchubertSandwich.RangeAvoidance.UniformTreeCodec
import SchubertSandwich.RangeAvoidance.RefutationCode
import SchubertSandwich.RangeAvoidance.FailureRecordReverse

/-!
# One fixed wire for both first failures

The tree-record prefix has its prescribed fixed length and the reverse record occupies the suffix.
Their unique valid encodings therefore give exactly one combined wire and one omitted output pair.
-/

namespace RangeAvoidance

/-- The combined wire has one quadratic tree prefix and one quadratic reverse suffix. -/
def combinedRecordLength (m : ℕ) : ℕ :=
  failureRecordLength m (2 * m + 1) + reverseRecordLength m

/-- Decode the two records from the fixed tree-prefix boundary. -/
def decodeCombinedRecord (m : ℕ) (code : List Bool) : CombinedRecord m :=
  (decodeFailureRecord m (2 * m + 1) (code.take (failureRecordLength m (2 * m + 1))),
    decodeReverseRecord m (code.drop (failureRecordLength m (2 * m + 1))))

/-- Validity checks the tree prefix and the reverse suffix at its two decoded child roots. -/
def EncodedCombinedValid {m : ℕ}
    (c : List.Vector Bool m → List.Vector Bool m × Bool) (code : List Bool) : Prop :=
  EncodedFailureValid (iteratedMap c) (code.take (failureRecordLength m (2 * m + 1))) ∧
    EncodedReverseValid c (zeroWord m) (decodeCombinedRecord m code).1.leftRoot
      (decodeCombinedRecord m code).1.rightRoot (code.drop (failureRecordLength m (2 * m + 1)))

/-- A valid combined wire decodes to the two first-failure records. -/
theorem EncodedCombinedValid.valid {m : ℕ}
    {c : List.Vector Bool m → List.Vector Bool m × Bool} {code : List Bool}
    (h : EncodedCombinedValid c code) : (decodeCombinedRecord m code).Valid c :=
  ⟨h.1.2, h.2.2⟩

/-- Both canonical fields force the exact combined fixed length. -/
theorem EncodedCombinedValid.length {m : ℕ}
    {c : List.Vector Bool m → List.Vector Bool m × Bool} {code : List Bool}
    (h : EncodedCombinedValid c code) : code.length = combinedRecordLength m := by
  have ht := h.1.1.length
  have hr := h.2.length
  have hsplit := congrArg List.length
    (List.take_append_drop (failureRecordLength m (2 * m + 1)) code)
  rw [List.length_append, ht, hr] at hsplit
  exact hsplit.symm

/-- Positive width gives exactly one valid combined first-failure bitstring. -/
theorem existsUnique_encodedCombinedRecord {m : ℕ} (hm : 0 < m)
    (c : List.Vector Bool m → List.Vector Bool m × Bool) :
    ∃! code, EncodedCombinedValid c code := by
  obtain ⟨treeCode, htree, htreeUnique⟩ := existsUnique_encodedFailureRecord hm (iteratedMap c)
  let treeRecord := decodeFailureRecord m (2 * m + 1) treeCode
  obtain ⟨reverseCode, hreverse, hreverseUnique⟩ := existsUnique_encodedReverseRecord c
    (zeroWord m) treeRecord.leftRoot treeRecord.rightRoot
    (FailureRecord.Valid.excludes (iteratedMap c) (pairTreeLeaf m) (2 * m + 1) htree.2)
  have hlength := htree.1.length
  have htake : (treeCode ++ reverseCode).take (failureRecordLength m (2 * m + 1)) =
      treeCode := List.take_left' hlength
  have hdrop : (treeCode ++ reverseCode).drop (failureRecordLength m (2 * m + 1)) =
      reverseCode := List.drop_left' hlength
  refine ⟨treeCode ++ reverseCode, ?_, ?_⟩
  · simpa only [EncodedCombinedValid, decodeCombinedRecord, htake, hdrop] using
      And.intro htree hreverse
  · intro code hcode
    have heqTree := htreeUnique _ hcode.1
    have heqReverse : code.drop (failureRecordLength m (2 * m + 1)) = reverseCode := by
      apply hreverseUnique
      simpa only [decodeCombinedRecord, heqTree] using hcode.2
    rw [← List.take_append_drop (failureRecordLength m (2 * m + 1)) code,
      heqTree, heqReverse]

/-- The failed reverse transition decoded from the combined wire is outside the original range. -/
theorem EncodedCombinedValid.omitted {m : ℕ}
    {c : List.Vector Bool m → List.Vector Bool m × Bool} {code : List Bool}
    (h : EncodedCombinedValid c code) :
    ∀ previous, c previous ≠ combinedFailurePair (decodeCombinedRecord m code) :=
  h.valid.omitted

end RangeAvoidance
