import SchubertSandwich.RangeAvoidance.Refutation
import SchubertSandwich.RangeAvoidance.UniformRecord

/-!
# Unique fixed-length encodings of failed reverse walks

Canonical field formatting gives one bitstring for every valid padded reverse record. A format
failure or one bounded local predecessor challenge refutes every other candidate bitstring.
-/

namespace RangeAvoidance

/-- A bitstring encodes a valid failed reverse record in the prescribed fixed-width format. -/
def EncodedReverseValid {m : ℕ}
    (c : List.Vector Bool m → List.Vector Bool m × Bool)
    (padding state bits : List.Vector Bool m) (code : List Bool) : Prop :=
  CanonicalReverseCode m code ∧
    ValidReverseRecord c padding state bits.val (decodeReverseRecord m code)

/-- A local challenge also refutes a failure of the record's canonical bit format. -/
def EncodedReverseRefutes {m : ℕ}
    (c : List.Vector Bool m → List.Vector Bool m × Bool)
    (padding state bits : List.Vector Bool m) (code : List Bool)
    (stage : ℕ) (candidate : List.Vector Bool m) : Prop :=
  ¬CanonicalReverseCode m code ∨
    ReverseRefutes c padding state bits.val (decodeReverseRecord m code) stage candidate

/-- Every invalid record string has a bounded local format or predecessor refutation. -/
theorem encodedReverseInvalid_iff_refutation {m : ℕ}
    (c : List.Vector Bool m → List.Vector Bool m × Bool)
    (padding state bits : List.Vector Bool m) (code : List Bool) :
    ¬EncodedReverseValid c padding state bits code ↔
      ∃ stage, stage < m + 1 ∧
        ∃ candidate, EncodedReverseRefutes c padding state bits code stage candidate := by
  constructor
  · intro hinvalid
    by_cases hformat : CanonicalReverseCode m code
    · have hbad : ¬ValidReverseRecord c padding state bits.val (decodeReverseRecord m code) := by
        intro hvalid
        exact hinvalid ⟨hformat, hvalid⟩
      obtain ⟨stage, hstage, candidate, hcandidate⟩ :=
        (invalidReverseRecord_iff_refutation c padding state bits.val _).mp hbad
      refine ⟨stage, ?_, candidate, Or.inr hcandidate⟩
      simpa only [bits.property] using hstage
    · exact ⟨0, by omega, padding, Or.inl hformat⟩
  · rintro ⟨stage, _, candidate, hbad⟩ hvalid
    rcases hbad with hformat | hlocal
    · exact hformat hvalid.1
    · exact hvalid.2.no_refutation stage candidate hlocal

/-- Omission by the iterated map gives exactly one valid reverse-record bitstring. -/
theorem existsUnique_encodedReverseRecord {m : ℕ}
    (c : List.Vector Bool m → List.Vector Bool m × Bool)
    (padding state bits : List.Vector Bool m)
    (homitted : ∀ start, iteratedMap c start ≠ (state, bits)) :
    ∃! code, EncodedReverseValid c padding state bits code := by
  obtain ⟨record, hvalid, hunique⟩ :=
    existsUnique_reverseRecord_of_omitted c padding state bits homitted
  have hstop : record.stop ≤ m := by simpa only [bits.property] using hvalid.1.stop_le
  have hlength : record.states.length = m + 1 := by
    simpa only [bits.property] using hvalid.1.length
  refine ⟨reverseRecordCode padding record, ?_, ?_⟩
  · refine ⟨reverseRecordCode_canonical padding record hstop hlength, ?_⟩
    rw [decode_reverseRecordCode padding record hstop hlength]
    exact hvalid
  · intro code hcode
    have hrecord : decodeReverseRecord m code = record := hunique _ hcode.2
    rw [hcode.1.eq_recordCode padding, hrecord]

/-- Every valid record string has the same prescribed quadratic bit length. -/
theorem EncodedReverseValid.length {m : ℕ}
    {c : List.Vector Bool m → List.Vector Bool m × Bool}
    {padding state bits : List.Vector Bool m} {code : List Bool}
    (h : EncodedReverseValid c padding state bits code) : code.length = reverseRecordLength m :=
  h.1.length

/-- The record's failed transition excludes its decoded state-and-bit pair. -/
theorem EncodedReverseValid.omitted {m : ℕ}
    {c : List.Vector Bool m → List.Vector Bool m × Bool}
    {padding state bits : List.Vector Bool m} {code : List Bool}
    (h : EncodedReverseValid c padding state bits code) :
    ∀ previous, c previous ≠ reverseFailurePair padding bits.val (decodeReverseRecord m code) :=
  h.2.omitted

end RangeAvoidance
