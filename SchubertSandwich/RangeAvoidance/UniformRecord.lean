import SchubertSandwich.RangeAvoidance.ReverseWalk
import SchubertSandwich.Encodings.FixedFields
import Mathlib.Data.List.Basic

/-!
# Fixed binary fields for reverse records

A reverse record stores its stop as a unary prefix of m bits, followed by m+1 state words of m bits.
These fields have a fixed quadratic total length and decode through the existing padded block
reader.
-/

namespace RangeAvoidance

open LinearProgramming

/-- A unary stopping index in a fixed-width field. -/
def stopField (width stop : ℕ) : List Bool :=
  List.replicate stop true ++ List.replicate (width - stop) false

/-- A bounded stopping index has exactly the prescribed field width. -/
theorem stopField_length {width stop : ℕ} (hstop : stop ≤ width) :
    (stopField width stop).length = width := by
  simp only [stopField, List.length_append, List.length_replicate]
  omega

/-- The leading true run of a stopping field gives its stopping index. -/
theorem stopField_leading (width stop : ℕ) :
    ((stopField width stop).takeWhile id).length = stop := by
  rw [stopField, List.takeWhile_append_of_pos (by
    intro bit hbit
    exact List.eq_of_mem_replicate hbit)]
  simp

/-- Read the stopping index from the first fixed-width field. -/
def decodeStop (width : ℕ) (code : List Bool) : ℕ :=
  ((code.take width).takeWhile id).length

/-- Every decoded stopping index is bounded by the field width. -/
theorem decodeStop_le (width : ℕ) (code : List Bool) : decodeStop width code ≤ width :=
  (List.takeWhile_sublist (l := code.take width) id).length_le.trans (List.length_take_le _ _)

/-- Serialize exactly m+1 fixed-width state labels in increasing stage order. -/
def recordStateBits {m : ℕ} (padding : List.Vector Bool m)
    (record : ReverseWalkRecord (List.Vector Bool m)) : List Bool :=
  (List.range (m + 1)).flatMap fun i => (record.states.getD i padding).val

/-- The state fields have one m-bit slot for each of m+1 stages. -/
theorem recordStateBits_length {m : ℕ} (padding : List.Vector Bool m)
    (record : ReverseWalkRecord (List.Vector Bool m)) :
    (recordStateBits padding record).length = (m + 1) * m :=
  length_flatMap_range_const (m + 1) m _ (fun _ => List.Vector.toList_length _)

/-- The prescribed total bit length of a reverse record. -/
def reverseRecordLength (m : ℕ) : ℕ := m + (m + 1) * m

/-- Serialize the stop field followed by the fixed number of state fields. -/
def reverseRecordCode {m : ℕ} (padding : List.Vector Bool m)
    (record : ReverseWalkRecord (List.Vector Bool m)) : List Bool :=
  stopField m record.stop ++ recordStateBits padding record

/-- Every record with bounded stop has the common quadratic bit length. -/
theorem reverseRecordCode_length {m : ℕ} (padding : List.Vector Bool m)
    (record : ReverseWalkRecord (List.Vector Bool m)) (hstop : record.stop ≤ m) :
    (reverseRecordCode padding record).length = reverseRecordLength m := by
  rw [reverseRecordCode, List.length_append, stopField_length hstop, recordStateBits_length]
  rfl

/-- Read one fixed-width state field after the stopping field. -/
def decodeReverseState (m : ℕ) (code : List Bool) (i : ℕ) : List.Vector Bool m :=
  ⟨blockOf m (code.drop m) i, length_blockOf _ _ _⟩

/-- Decode the stop and every state field, padding a truncated state field by false bits. -/
def decodeReverseRecord (m : ℕ) (code : List Bool) : ReverseWalkRecord (List.Vector Bool m) :=
  ⟨decodeStop m code, List.ofFn fun i : Fin (m + 1) => decodeReverseState m code i.val⟩

/-- The total decoder always materializes the fixed number of state slots. -/
theorem decodeReverseRecord_length (m : ℕ) (code : List Bool) :
    (decodeReverseRecord m code).states.length = m + 1 := List.length_ofFn

/-- Reading an active decoded state reads the corresponding existing fixed-width block. -/
theorem decodeReverseRecord_state (m : ℕ) (code : List Bool) (padding : List.Vector Bool m)
    (i : ℕ) (hi : i < m + 1) :
    (decodeReverseRecord m code).states.getD i padding =
      decodeReverseState m code i := by
  rw [List.getD_eq_getElem _ padding (by rw [decodeReverseRecord_length]; exact hi)]
  exact List.getElem_ofFn _

/-- Reading a serialized record returns its stop field and state payload separately. -/
theorem reverseRecordCode_fields {m : ℕ} (padding : List.Vector Bool m)
    (record : ReverseWalkRecord (List.Vector Bool m)) (hstop : record.stop ≤ m) :
    (reverseRecordCode padding record).take m = stopField m record.stop ∧
      (reverseRecordCode padding record).drop m = recordStateBits padding record := by
  have hlength := stopField_length hstop
  constructor
  · simpa only [reverseRecordCode, hlength] using
      (List.take_append_length (l₁ := stopField m record.stop)
        (l₂ := recordStateBits padding record))
  · simpa only [reverseRecordCode, hlength] using
      (List.drop_append_length (l₁ := stopField m record.stop)
        (l₂ := recordStateBits padding record))

/-- Decoding a bounded, correctly sized record recovers that exact record. -/
theorem decode_reverseRecordCode {m : ℕ} (padding : List.Vector Bool m)
    (record : ReverseWalkRecord (List.Vector Bool m)) (hstop : record.stop ≤ m)
    (hlength : record.states.length = m + 1) :
    decodeReverseRecord m (reverseRecordCode padding record) = record := by
  apply ReverseWalkRecord.ext
  · change decodeStop m (reverseRecordCode padding record) = record.stop
    rw [decodeStop, (reverseRecordCode_fields padding record hstop).1, stopField_leading]
  · apply List.ext_getElem
    · exact (decodeReverseRecord_length _ _).trans hlength.symm
    · intro i hi hj
      have hib : i < m + 1 := by rwa [hlength] at hj
      have hstate := decodeReverseRecord_state m (reverseRecordCode padding record) padding i hib
      rw [List.getD_eq_getElem _ padding hi] at hstate
      apply List.Vector.toList_injective
      have hblock := blockOf_flatMap
        (W := m) (g := fun j => (record.states.getD j padding).val)
        (fun j => List.Vector.toList_length _) (m + 1) i hib
      have hvalue := congrArg (fun word : List.Vector Bool m => word.val) hstate
      change _ = blockOf m ((reverseRecordCode padding record).drop m) i at hvalue
      rw [(reverseRecordCode_fields padding record hstop).2] at hvalue
      exact hvalue.trans (hblock.trans
        (congrArg (fun word : List.Vector Bool m => word.val)
          (List.getD_eq_getElem record.states padding hj)))

/-- The fixed code distinguishes all bounded records of the prescribed state length. -/
theorem reverseRecordCode_injective {m : ℕ} (padding : List.Vector Bool m)
    {first second : ReverseWalkRecord (List.Vector Bool m)}
    (hf : first.stop ≤ m) (hs : second.stop ≤ m)
    (hlf : first.states.length = m + 1) (hls : second.states.length = m + 1)
    (hcode : reverseRecordCode padding first = reverseRecordCode padding second) :
    first = second := by
  have h := congrArg (decodeReverseRecord m) hcode
  simpa only [decode_reverseRecordCode padding first hf hlf,
    decode_reverseRecordCode padding second hs hls] using h

/-- Rewrite each decoded field in the one prescribed stop-and-state format. -/
def reserializeReverseCode (m : ℕ) (code : List Bool) : List Bool :=
  stopField m (decodeStop m code) ++
    (List.range (m + 1)).flatMap fun i => blockOf m (code.drop m) i

/-- Field-by-field reserialization is exactly the encoding of the total decoded record. -/
theorem reserializeReverseCode_eq (m : ℕ) (code : List Bool) (padding : List.Vector Bool m) :
    reserializeReverseCode m code = reverseRecordCode padding (decodeReverseRecord m code) := by
  apply congrArg (fun payload => stopField m (decodeStop m code) ++ payload)
  apply List.flatMap_congr
  intro i hi
  have hib : i < m + 1 := List.mem_range.mp hi
  exact (congrArg (fun word : List.Vector Bool m => word.val)
    (decodeReverseRecord_state m code padding i hib)).symm

/-- Reserialization always writes exactly the common reverse-record bit length. -/
theorem reserializeReverseCode_length (m : ℕ) (code : List Bool) :
    (reserializeReverseCode m code).length = reverseRecordLength m := by
  rw [reserializeReverseCode, List.length_append, stopField_length (decodeStop_le m code),
    length_flatMap_range_const (m + 1) m _ (fun _ => length_blockOf _ _ _)]
  rfl

/-- A canonical reverse code is unchanged by decoding and reserializing its fixed fields. -/
def CanonicalReverseCode (m : ℕ) (code : List Bool) : Prop := reserializeReverseCode m code = code

/-- Canonical codes have the prescribed common bit length. -/
theorem CanonicalReverseCode.length {m : ℕ} {code : List Bool}
    (h : CanonicalReverseCode m code) : code.length = reverseRecordLength m := by
  rw [← h]
  exact reserializeReverseCode_length m code

/-- Every bounded record of the prescribed state count has a canonical code. -/
theorem reverseRecordCode_canonical {m : ℕ} (padding : List.Vector Bool m)
    (record : ReverseWalkRecord (List.Vector Bool m)) (hstop : record.stop ≤ m)
    (hlength : record.states.length = m + 1) :
    CanonicalReverseCode m (reverseRecordCode padding record) := by
  rw [CanonicalReverseCode, reserializeReverseCode_eq m _ padding,
    decode_reverseRecordCode padding record hstop hlength]

/-- A canonical string is the sole encoding of its decoded record. -/
theorem CanonicalReverseCode.eq_recordCode {m : ℕ} {code : List Bool}
    (h : CanonicalReverseCode m code) (padding : List.Vector Bool m) :
    code = reverseRecordCode padding (decodeReverseRecord m code) :=
  h.symm.trans (reserializeReverseCode_eq m code padding)

end RangeAvoidance
