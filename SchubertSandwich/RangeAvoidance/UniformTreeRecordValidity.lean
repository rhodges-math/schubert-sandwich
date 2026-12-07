import SchubertSandwich.RangeAvoidance.UniformTreeRecordSubtrees

/-! # The level-local characterization of first failure validity

For the exact sibling shape, validity is equivalent to an internal failure address,
an omitted child pair, and correct completion of every level-and-side stored subtree.
-/

namespace RangeAvoidance

/-- Exact sibling shape permits validity checking solely at address levels and failed children. -/
theorem FailureRecord.valid_iff_levels {α : Type*} [Fintype α] [LinearOrder α]
    (padding : α) (D : α → α × α) (leaf : List Bool → α)
    (height : ℕ) (r : FailureRecord α)
    (hshape : r.leftSiblings.length = r.address.count true) :
    r.Valid D leaf height ↔
      r.address.length < height ∧ (∀ a, D a ≠ (r.leftRoot, r.rightRoot)) ∧
      ∀ (level : ℕ) (side : Bool), failureSubtreePosition r level side →
        treeValid D (fun p => leaf (failureSubtreePath r level side ++ p))
          (failureSubtreeHeight height level)
          (.complete (failureSubtreeRoot padding r level side)) := by
  constructor
  · rintro ⟨f, hparse, hv⟩
    have hr := (FailureRecord.parse_eq_some_iff r f).mp hparse
    have hlocal := (TreeFailure.valid_iff_local D leaf height f).mp hv
    have haddress : r.address.length < height := by simpa only [hr] using hlocal.1
    refine ⟨haddress, ?_, ?_⟩
    · apply (leastPreimage_eq_none_iff D (r.leftRoot, r.rightRoot)).mp
      simpa only [hr] using hlocal.2.1
    · intro level side hp
      have hm := (FailureRecord.completedSubtrees_mem_iff_level padding r f height
        hparse haddress (failureStoredSubtree padding r height level side)).mpr
          ⟨level, side, hp, rfl⟩
      exact hlocal.2.2 _ hm
  · rintro ⟨haddress, homitted, hsubtrees⟩
    obtain ⟨f, hparse⟩ := (FailureRecord.parse_exists_iff r).mpr hshape
    have hr := (FailureRecord.parse_eq_some_iff r f).mp hparse
    refine ⟨f, hparse, (TreeFailure.valid_iff_local D leaf height f).mpr ⟨?_, ?_, ?_⟩⟩
    · simpa only [hr] using haddress
    · have hn := (leastPreimage_eq_none_iff D (r.leftRoot, r.rightRoot)).mpr homitted
      simpa only [hr] using hn
    · intro s hs
      obtain ⟨level, side, hp, rfl⟩ :=
        (FailureRecord.completedSubtrees_mem_iff_level padding r f height
          hparse haddress s).mp hs
      exact hsubtrees level side hp

end RangeAvoidance
