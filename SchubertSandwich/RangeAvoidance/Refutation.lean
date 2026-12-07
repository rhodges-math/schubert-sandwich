import SchubertSandwich.RangeAvoidance.ReverseWalkValidity

/-!
# Finite refutations of reverse records

A failed reverse record is invalid exactly when a local shape, transition, or leastness check fails.
The only nondeterministic refutation data are a stage and a candidate predecessor label.
-/

namespace RangeAvoidance

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- A valid reverse record stops at a failed search and obeys the local padded-trace equations. -/
def ValidReverseRecord (c : α → α × Bool) (padding state : α) (bits : List Bool)
    (record : ReverseWalkRecord α) : Prop :=
  ReverseWalkSpec c padding state bits record ∧ record.stop < bits.length

/-- The elementary shape and padding checks needed before testing predecessor equations. -/
def ReverseRecordShape (padding state : α) (bits : List Bool) (record : ReverseWalkRecord α) :
    Prop :=
  record.states.length = bits.length + 1 ∧ record.stop < bits.length ∧
  record.states.getD 0 padding = state ∧
  ∀ i < bits.length + 1, record.stop < i → record.states.getD i padding = padding

/-- A stage and label refute malformed shape, a wrong transition, a smaller predecessor,
or the absence of a predecessor at the claimed failure. -/
def ReverseRefutes (c : α → α × Bool) (padding state : α) (bits : List Bool)
    (record : ReverseWalkRecord α) (stage : ℕ) (candidate : α) : Prop :=
  ¬ReverseRecordShape padding state bits record ∨
  (stage < record.stop ∧ c (record.states.getD (stage + 1) padding) ≠
    (record.states.getD stage padding, bits.getD stage false)) ∨
  (stage < record.stop ∧ candidate < record.states.getD (stage + 1) padding ∧
    c candidate = (record.states.getD stage padding, bits.getD stage false)) ∨
  c candidate = (record.states.getD record.stop padding, bits.getD record.stop false)

/-- A valid record admits no refutation at any bounded stage and candidate label. -/
theorem ValidReverseRecord.no_refutation {c : α → α × Bool} {padding state : α}
    {bits : List Bool} {record : ReverseWalkRecord α}
    (h : ValidReverseRecord c padding state bits record) (stage : ℕ) (candidate : α) :
    ¬ReverseRefutes c padding state bits record stage candidate := by
  have hshape : ReverseRecordShape padding state bits record :=
    ⟨h.1.length, h.2, h.1.initial, fun i _ hi => h.1.padded i hi⟩
  intro hbad
  rcases hbad with hbad | hbad | hbad | hbad
  · exact hbad hshape
  · exact hbad.2 ((leastPreimage_eq_some_iff c _ _).mp (h.1.edge stage hbad.1)).1
  · exact ((leastPreimage_eq_some_iff c _ _).mp (h.1.edge stage hbad.1)).2
      candidate hbad.2.1 hbad.2.2
  · exact ((leastPreimage_eq_none_iff c _).mp (h.1.failed h.2)) candidate hbad

/-- Absence of bounded local refutations proves all reverse-record validity conditions. -/
theorem validReverseRecord_of_no_refutation {c : α → α × Bool} {padding state : α}
    {bits : List Bool} {record : ReverseWalkRecord α}
    (h : ∀ stage < bits.length + 1, ∀ candidate,
      ¬ReverseRefutes c padding state bits record stage candidate) :
    ValidReverseRecord c padding state bits record := by
  have hshape : ReverseRecordShape padding state bits record := by
    by_contra hbad
    exact h 0 (by omega) state (Or.inl hbad)
  have hstop : record.stop < bits.length := hshape.2.1
  refine ⟨⟨hshape.1, Nat.le_of_lt hshape.2.1, hshape.2.2.1, ?_, ?_, ?_⟩, hshape.2.1⟩
  · intro i hi
    apply (leastPreimage_eq_some_iff c _ _).mpr
    refine ⟨?_, ?_⟩
    · by_contra hbad
      exact h i (by omega) state (Or.inr (Or.inl ⟨hi, hbad⟩))
    · intro candidate hless hmap
      exact h i (by omega) candidate (Or.inr (Or.inr (Or.inl ⟨hi, hless, hmap⟩)))
  · intro _
    apply (leastPreimage_eq_none_iff c _).mpr
    intro candidate hmap
    exact h 0 (by omega) candidate (Or.inr (Or.inr (Or.inr hmap)))
  · intro i hi
    by_cases hbound : i < bits.length + 1
    · exact hshape.2.2.2 i hbound hi
    · exact List.getD_eq_default record.states padding (by rw [hshape.1]; omega)

/-- Reverse-record validity is the universal absence of polynomially sized local refutations. -/
theorem validReverseRecord_iff_no_refutation (c : α → α × Bool) (padding state : α)
    (bits : List Bool) (record : ReverseWalkRecord α) :
    ValidReverseRecord c padding state bits record ↔
      ∀ stage < bits.length + 1, ∀ candidate,
        ¬ReverseRefutes c padding state bits record stage candidate :=
  ⟨fun h stage _ candidate => h.no_refutation stage candidate, validReverseRecord_of_no_refutation⟩

/-- Every invalid record has a single bounded-stage, single-label local refutation. -/
theorem invalidReverseRecord_iff_refutation (c : α → α × Bool) (padding state : α)
    (bits : List Bool) (record : ReverseWalkRecord α) :
    ¬ValidReverseRecord c padding state bits record ↔
      ∃ stage, stage < bits.length + 1 ∧
        ∃ candidate, ReverseRefutes c padding state bits record stage candidate := by
  classical
  rw [validReverseRecord_iff_no_refutation]
  push Not
  rfl

/-- The failed step's state and emitted bit are the decoded omitted pair. -/
def reverseFailurePair (padding : α) (bits : List Bool) (record : ReverseWalkRecord α) : α × Bool :=
  (record.states.getD record.stop padding, bits.getD record.stop false)

/-- A valid failed reverse record decodes a value outside the original expanding map's range. -/
theorem ValidReverseRecord.omitted {c : α → α × Bool} {padding state : α}
    {bits : List Bool} {record : ReverseWalkRecord α}
    (h : ValidReverseRecord c padding state bits record) :
    ∀ previous, c previous ≠ reverseFailurePair padding bits record :=
  (leastPreimage_eq_none_iff c _).mp (h.1.failed h.2)

/-- The failed reverse record associated with an omitted iterated output exists uniquely. -/
theorem existsUnique_reverseRecord_of_omitted {m : ℕ}
    (c : List.Vector Bool m → List.Vector Bool m × Bool)
    (padding state bits : List.Vector Bool m)
    (homitted : ∀ start, iteratedMap c start ≠ (state, bits)) :
    ∃! record, ValidReverseRecord c padding state bits.val record := by
  refine ⟨reverseRecord c padding state bits.val, ?_, ?_⟩
  · refine ⟨reverseRecord_spec c padding state bits.val, ?_⟩
    simpa only [bits.property] using reverseRecord_stop_lt_of_omitted c padding state bits homitted
  · intro record hrecord
    exact hrecord.1.unique (reverseRecord_spec c padding state bits.val)

end RangeAvoidance
