import SchubertSandwich.RangeAvoidance.UniformRecord
import SchubertSandwich.RangeAvoidance.FailureRecordReverse

/-! # Fixed fields for the first postorder failure record

The unary address length and false-padded address each occupy H bits. Two child roots
and H sibling-root slots occupy the remaining fixed-width fields; unused roots are zero.
-/

namespace RangeAvoidance

open LinearProgramming

/-- The first two root slots are the failed children; subsequent slots are left siblings. -/
def failureRootAt (m : ℕ) (r : FailureRecord (List.Vector Bool m)) (i : ℕ) :
    List.Vector Bool m :=
  (r.leftRoot :: r.rightRoot :: r.leftSiblings).getD i (zeroWord m)

/-- The fixed root block contains the two children followed by H padded sibling slots. -/
def failureRootBits (m H : ℕ) (r : FailureRecord (List.Vector Bool m)) : List Bool :=
  (List.range (H + 2)).flatMap fun i => (failureRootAt m r i).val

/-- Every root field has m bits, including every padding field. -/
theorem failureRootBits_length (m H : ℕ) (r : FailureRecord (List.Vector Bool m)) :
    (failureRootBits m H r).length = (H + 2) * m := by
  exact length_flatMap_range_const (H + 2) m _ (fun i => (failureRootAt m r i).2)

/-- The record wire uses two H-bit fields and H+2 root fields of m bits. -/
def failureRecordLength (m H : ℕ) : ℕ := 2 * H + (H + 2) * m

/-- Serialize the address and its root labels in the fixed first-record layout. -/
def failureRecordCode (m H : ℕ) (r : FailureRecord (List.Vector Bool m)) : List Bool :=
  stopField H r.address.length ++ (blockOf H r.address 0 ++ failureRootBits m H r)

/-- A bounded address gives the exact prescribed wire length. -/
theorem failureRecordCode_length (m H : ℕ) (r : FailureRecord (List.Vector Bool m))
    (haddress : r.address.length ≤ H) :
    (failureRecordCode m H r).length = failureRecordLength m H := by
  simp only [failureRecordCode, List.length_append, stopField_length haddress,
    length_blockOf, failureRootBits_length, failureRecordLength]
  omega

/-- The decoded address is the unary-length prefix of the padded path field. -/
def failureAddress (H : ℕ) (code : List Bool) : List Bool :=
  (code.drop H).take (decodeStop H code)

/-- Read any root slot, returning the zero word beyond the available wire. -/
def failureRootSlot (m H : ℕ) (code : List Bool) (i : ℕ) : List.Vector Bool m :=
  ⟨blockOf m (code.drop (2 * H)) i, length_blockOf _ _ _⟩

/-- Decode exactly one sibling root for each right turn of the decoded address. -/
def decodeFailureRecord (m H : ℕ) (code : List Bool) :
    FailureRecord (List.Vector Bool m) where
  address := failureAddress H code
  leftRoot := failureRootSlot m H code 0
  rightRoot := failureRootSlot m H code 1
  leftSiblings := (List.range ((failureAddress H code).count true)).map fun i =>
    failureRootSlot m H code (i + 2)

/-- Decoding always yields an address bounded by the fixed path field. -/
theorem failureAddress_length_le (H : ℕ) (code : List Bool) :
    (failureAddress H code).length ≤ H := by
  exact (List.length_take_le _ _).trans (decodeStop_le H code)

/-- The decoder produces precisely the number of siblings required by its address. -/
theorem decodeFailureRecord_shape (m H : ℕ) (code : List Bool) :
    (decodeFailureRecord m H code).leftSiblings.length =
      (decodeFailureRecord m H code).address.count true := by
  simp only [decodeFailureRecord, List.length_map, List.length_range]

/-- Decoded active root slots read the wire; all remaining root slots have the zero label. -/
theorem failureRootAt_decodeFailureRecord (m H : ℕ) (code : List Bool) (i : ℕ) :
    failureRootAt m (decodeFailureRecord m H code) i =
      if i < (failureAddress H code).count true + 2 then failureRootSlot m H code i
      else zeroWord m := by
  cases i with
  | zero => simp [failureRootAt, decodeFailureRecord]
  | succ i =>
    cases i with
    | zero => simp [failureRootAt, decodeFailureRecord]
    | succ j =>
      change ((List.range ((failureAddress H code).count true)).map
        (fun i => failureRootSlot m H code (i + 2))).getD j (zeroWord m) =
          if j + 2 < (failureAddress H code).count true + 2 then
            failureRootSlot m H code (j + 2) else zeroWord m
      by_cases hj : j < (failureAddress H code).count true
      · simp only [Nat.add_lt_add_iff_right, ite_eq_left hj]
        rw [List.getD_eq_getElem _ _ (by
          simpa only [List.length_map, List.length_range] using hj)]
        simp only [List.getElem_map, List.getElem_range]
      · simp only [Nat.add_lt_add_iff_right, ite_eq_right hj]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
          simpa only [List.length_map, List.length_range] using Nat.le_of_not_lt hj)]
        rfl

/-- The unary header, padded address and root block occupy their stated positions. -/
theorem failureRecordCode_fields (m H : ℕ) (r : FailureRecord (List.Vector Bool m))
    (haddress : r.address.length ≤ H) :
    (failureRecordCode m H r).take H = stopField H r.address.length ∧
      (failureRecordCode m H r).drop H = blockOf H r.address 0 ++ failureRootBits m H r ∧
      (failureRecordCode m H r).drop (2 * H) = failureRootBits m H r := by
  have hstop := stopField_length haddress
  have hb : (blockOf H r.address 0).length = H := length_blockOf _ _ _
  have hd : (failureRecordCode m H r).drop H =
      blockOf H r.address 0 ++ failureRootBits m H r := by
    exact List.drop_left' hstop
  constructor
  · unfold failureRecordCode
    exact List.take_left' hstop
  constructor
  · exact hd
  · rw [two_mul, ← List.drop_drop, hd]
    exact List.drop_left' hb

/-- A bounded encoded address has exactly its original unary length. -/
theorem decodeStop_failureRecordCode (m H : ℕ) (r : FailureRecord (List.Vector Bool m))
    (haddress : r.address.length ≤ H) :
    decodeStop H (failureRecordCode m H r) = r.address.length := by
  unfold decodeStop
  rw [(failureRecordCode_fields m H r haddress).1, stopField_leading]

/-- Reading the path field of a bounded record recovers its original address. -/
theorem failureAddress_code (m H : ℕ) (r : FailureRecord (List.Vector Bool m))
    (haddress : r.address.length ≤ H) :
    failureAddress H (failureRecordCode m H r) = r.address := by
  unfold failureAddress
  rw [decodeStop_failureRecordCode m H r haddress,
    (failureRecordCode_fields m H r haddress).2.1]
  rw [List.take_append_of_le_length (by simpa using haddress)]
  simp only [blockOf, Nat.zero_mul, List.drop_zero, List.take_take,
    Nat.min_eq_left haddress]
  exact List.take_left

/-- Every root slot within the fixed root block recovers the corresponding stored root. -/
theorem failureRootSlot_code (m H : ℕ) (r : FailureRecord (List.Vector Bool m))
    (haddress : r.address.length ≤ H) {i : ℕ} (hi : i < H + 2) :
    failureRootSlot m H (failureRecordCode m H r) i = failureRootAt m r i := by
  apply Subtype.ext
  change blockOf m ((failureRecordCode m H r).drop (2 * H)) i = _
  rw [(failureRecordCode_fields m H r haddress).2.2]
  exact blockOf_flatMap (fun j => (failureRootAt m r j).2) _ _ hi

end RangeAvoidance
