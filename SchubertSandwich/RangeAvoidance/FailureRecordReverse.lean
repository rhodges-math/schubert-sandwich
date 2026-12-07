import SchubertSandwich.RangeAvoidance.TreePairs
import SchubertSandwich.RangeAvoidance.FailureRecordRefutations
import SchubertSandwich.RangeAvoidance.Refutation

/-! # The unique tree-and-reverse range-avoidance record

The unique postorder failure supplies an omitted output of the iterated map.
Its least-predecessor reverse walk has a unique failed record with prescribed
zero padding. The combined record therefore remains unique and decodes to a
pair omitted by the original one-bit extension map.
-/

namespace RangeAvoidance

/-- The one prescribed padding label for every unused stored word. -/
def zeroWord (m : ℕ) : List.Vector Bool m := List.Vector.ofFn fun _ => false

/-- The two mathematical records, before their uniform fixed-width encoding. -/
abbrev CombinedRecord (m : ℕ) :=
  FailureRecord (List.Vector Bool m) × ReverseWalkRecord (List.Vector Bool m)

/-- A combined record contains the first tree failure and its first least-predecessor
reverse failure, with the prescribed zero padding. -/
def CombinedRecord.Valid {m : ℕ}
    (c : List.Vector Bool m → List.Vector Bool m × Bool) (record : CombinedRecord m) : Prop :=
  record.1.Valid (iteratedMap c) (pairTreeLeaf m) (2 * m + 1) ∧
    ValidReverseRecord c (zeroWord m) record.1.leftRoot record.1.rightRoot.val record.2

/-- Decode the original map's omitted pair from the failed reverse step. -/
def combinedFailurePair {m : ℕ} (record : CombinedRecord m) : List.Vector Bool m × Bool :=
  reverseFailurePair (zeroWord m) record.1.rightRoot.val record.2

/-- Exactly one combined first-failure record is valid for a positive bit length. -/
theorem existsUnique_combinedRecord {m : ℕ} (hm : 0 < m)
    (c : List.Vector Bool m → List.Vector Bool m × Bool) :
    ∃! record : CombinedRecord m, record.Valid c := by
  obtain ⟨r, hr, hrUnique⟩ := exists_unique_failureRecord hm (iteratedMap c)
  obtain ⟨s, hs, hsUnique⟩ := existsUnique_reverseRecord_of_omitted c (zeroWord m)
    r.leftRoot r.rightRoot
      (FailureRecord.Valid.excludes (iteratedMap c) (pairTreeLeaf m) (2 * m + 1) hr)
  refine ⟨(r, s), ⟨hr, hs⟩, ?_⟩
  rintro ⟨r', s'⟩ ⟨hr', hs'⟩
  have heq : r' = r := hrUnique r' hr'
  subst r'
  exact Prod.ext rfl (hsUnique s' hs')

/-- The pair decoded from a valid combined record is outside the original map's range. -/
theorem CombinedRecord.Valid.omitted {m : ℕ}
    {c : List.Vector Bool m → List.Vector Bool m × Bool} {record : CombinedRecord m}
    (hvalid : record.Valid c) : ∀ previous, c previous ≠ combinedFailurePair record :=
  hvalid.2.omitted

/-- A combined challenge targets the tree or one bounded reverse stage and predecessor. -/
abbrev CombinedChallenge (m : ℕ) :=
  FailureChallenge (List.Vector Bool m) ⊕ (ℕ × List.Vector Bool m)

/-- The combined local refutation test, with the reverse-stage bound made explicit. -/
def combinedRefutes {m : ℕ} (c : List.Vector Bool m → List.Vector Bool m × Bool)
    (record : CombinedRecord m) : CombinedChallenge m → Prop
  | .inl challenge => failureRefutes (iteratedMap c) (pairTreeLeaf m) (2 * m + 1)
      record.1 challenge
  | .inr (stage, candidate) => stage < m + 1 ∧
    ReverseRefutes c (zeroWord m) record.1.leftRoot record.1.rightRoot.val
      record.2 stage candidate

/-- Invalidity of the combined record is exactly existence of a local tree or reverse refutation. -/
theorem invalidCombinedRecord_iff_refutation {m : ℕ}
    (c : List.Vector Bool m → List.Vector Bool m × Bool) (record : CombinedRecord m) :
    ¬ record.Valid c ↔ ∃ challenge, combinedRefutes c record challenge := by
  classical
  constructor
  · intro hnot
    by_cases htree : record.1.Valid (iteratedMap c) (pairTreeLeaf m) (2 * m + 1)
    · have hreverse : ¬ ValidReverseRecord c (zeroWord m) record.1.leftRoot
          record.1.rightRoot.val record.2 := fun hr => hnot ⟨htree, hr⟩
      obtain ⟨stage, hstage, candidate, hchallenge⟩ :=
        (invalidReverseRecord_iff_refutation c (zeroWord m) record.1.leftRoot
          record.1.rightRoot.val record.2).mp hreverse
      refine ⟨.inr (stage, candidate), ?_, hchallenge⟩
      simpa only [record.1.rightRoot.property] using hstage
    · obtain ⟨challenge, hchallenge⟩ :=
        (invalidFailureRecord_iff_refutation (iteratedMap c) (pairTreeLeaf m)
          (2 * m + 1) record.1).mp htree
      exact ⟨.inl challenge, hchallenge⟩
  · rintro ⟨challenge, hchallenge⟩ hvalid
    cases challenge with
    | inl challenge =>
      exact (invalidFailureRecord_iff_refutation (iteratedMap c) (pairTreeLeaf m)
        (2 * m + 1) record.1).mpr ⟨challenge, hchallenge⟩ hvalid.1
    | inr challenge =>
      obtain ⟨stage, candidate⟩ := challenge
      obtain ⟨hstage, hrefutes⟩ := hchallenge
      apply (invalidReverseRecord_iff_refutation c (zeroWord m) record.1.leftRoot
        record.1.rightRoot.val record.2).mpr ⟨stage, ?_, candidate, hrefutes⟩ hvalid.2
      simpa only [record.1.rightRoot.property] using hstage

end RangeAvoidance
