import SchubertSandwich.RangeAvoidance.UniformTreeRecord

/-! # Canonical fixed codes for first failure records

Reserialization fixes the unused address and root fields. Bounded records with one
sibling per right turn round-trip exactly, so the unique postorder failure has one code.
-/

namespace RangeAvoidance

/-- Decoding the fixed fields recovers every bounded record of the required sibling shape. -/
theorem decode_failureRecordCode (m H : ℕ) (r : FailureRecord (List.Vector Bool m))
    (haddress : r.address.length ≤ H)
    (hshape : r.leftSiblings.length = r.address.count true) :
    decodeFailureRecord m H (failureRecordCode m H r) = r := by
  have ha := failureAddress_code m H r haddress
  have hl : failureRootSlot m H (failureRecordCode m H r) 0 = r.leftRoot := by
    simpa only [failureRootAt, List.getD_cons_zero] using
      failureRootSlot_code m H r haddress (by omega : 0 < H + 2)
  have hr : failureRootSlot m H (failureRecordCode m H r) 1 = r.rightRoot := by
    simpa only [failureRootAt, List.getD_cons_succ, List.getD_cons_zero] using
      failureRootSlot_code m H r haddress (by omega : 1 < H + 2)
  have hs : (decodeFailureRecord m H (failureRecordCode m H r)).leftSiblings =
      r.leftSiblings := by
    dsimp only [decodeFailureRecord]
    rw [ha, ← hshape]
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range]
    · intro i hi hj
      simp only [List.getElem_map, List.getElem_range]
      rw [failureRootSlot_code m H r haddress (by
        have : r.address.count true ≤ r.address.length := List.count_le_length
        omega : i + 2 < H + 2)]
      simpa only [failureRootAt, List.getD_cons_succ] using
        List.getD_eq_getElem r.leftSiblings (zeroWord m) hj
  cases r with
  | mk address leftRoot rightRoot siblings =>
    change FailureRecord.mk _ _ _ _ = FailureRecord.mk address leftRoot rightRoot siblings
    congr 1

/-- Two bounded, correctly shaped records with the same code coincide. -/
theorem failureRecordCode_injective (m H : ℕ)
    (first second : FailureRecord (List.Vector Bool m))
    (hfirst : first.address.length ≤ H)
    (hsecond : second.address.length ≤ H)
    (hsfirst : first.leftSiblings.length = first.address.count true)
    (hssecond : second.leftSiblings.length = second.address.count true)
    (heq : failureRecordCode m H first = failureRecordCode m H second) : first = second := by
  have h := congrArg (decodeFailureRecord m H) heq
  simpa only [decode_failureRecordCode m H first hfirst hsfirst,
    decode_failureRecordCode m H second hsecond hssecond] using h

/-- Replace every malformed or unused field by its canonical decoded representation. -/
def reserializeFailureCode (m H : ℕ) (code : List Bool) : List Bool :=
  failureRecordCode m H (decodeFailureRecord m H code)

/-- Reserialization always produces the prescribed fixed length. -/
theorem reserializeFailureCode_length (m H : ℕ) (code : List Bool) :
    (reserializeFailureCode m H code).length = failureRecordLength m H := by
  exact failureRecordCode_length m H _ (failureAddress_length_le H code)

/-- A canonical first-record code is unchanged by decoding and reserialization. -/
def CanonicalFailureCode (m H : ℕ) (code : List Bool) : Prop :=
  reserializeFailureCode m H code = code

/-- Canonical codes have exactly the fixed record length. -/
theorem CanonicalFailureCode.length {m H : ℕ} {code : List Bool}
    (h : CanonicalFailureCode m H code) : code.length = failureRecordLength m H := by
  rw [← h]
  exact reserializeFailureCode_length m H code

/-- Serializing a bounded record with one sibling per right turn gives a canonical code. -/
theorem failureRecordCode_canonical (m H : ℕ) (r : FailureRecord (List.Vector Bool m))
    (haddress : r.address.length ≤ H)
    (hshape : r.leftSiblings.length = r.address.count true) :
    CanonicalFailureCode m H (failureRecordCode m H r) := by
  unfold CanonicalFailureCode reserializeFailureCode
  rw [decode_failureRecordCode m H r haddress hshape]

/-- A canonical wire is exactly the serialization of its decoded record. -/
theorem CanonicalFailureCode.eq_recordCode {m H : ℕ} {code : List Bool}
    (h : CanonicalFailureCode m H code) :
    code = failureRecordCode m H (decodeFailureRecord m H code) := h.symm

/-- The decoder is injective on canonical fixed record wires. -/
theorem CanonicalFailureCode.decode_injective {m H : ℕ} {first second : List Bool}
    (hf : CanonicalFailureCode m H first) (hs : CanonicalFailureCode m H second)
    (heq : decodeFailureRecord m H first = decodeFailureRecord m H second) : first = second := by
  rw [hf.eq_recordCode, hs.eq_recordCode, heq]

/-- Encoded validity means a canonical wire for the genuine first postorder failure. -/
def EncodedFailureValid {m : ℕ}
    (D : List.Vector Bool m → List.Vector Bool m × List.Vector Bool m)
    (code : List Bool) : Prop :=
  CanonicalFailureCode m (2 * m + 1) code ∧
    (decodeFailureRecord m (2 * m + 1) code).Valid D (pairTreeLeaf m) (2 * m + 1)

/-- Every expanding label map has exactly one canonical wire for its first failed tree pair. -/
theorem existsUnique_encodedFailureRecord {m : ℕ} (hm : 0 < m)
    (D : List.Vector Bool m → List.Vector Bool m × List.Vector Bool m) :
    ∃! code, EncodedFailureValid D code := by
  obtain ⟨r, hr, huniq⟩ := exists_unique_failureRecord hm D
  have hshape := FailureRecord.Valid.shape D (pairTreeLeaf m) (2 * m + 1) hr
  refine ⟨failureRecordCode m (2 * m + 1) r, ?_, ?_⟩
  · refine ⟨failureRecordCode_canonical _ _ r (le_of_lt hshape.1) hshape.2, ?_⟩
    simpa only [decode_failureRecordCode _ _ r (le_of_lt hshape.1) hshape.2] using hr
  · intro code hcode
    have heq := huniq _ hcode.2
    exact hcode.1.eq_recordCode.trans (congrArg (failureRecordCode m (2 * m + 1)) heq)

end RangeAvoidance
