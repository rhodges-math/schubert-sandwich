import SchubertSandwich.RangeAvoidance.FailureRecordLocal

/-! # Local refutations of first-failure records

A refutation supplies a bad record shape, a preimage at the claimed failure,
or one wrong-leaf/smaller-parent challenge to a stored completed subtree.
Only its stored root and an address are used to recompute challenged labels.
-/

namespace RangeAvoidance

/-- The polynomial-size kinds of challenges to a proposed failure record. -/
inductive FailureChallenge (α : Type*) where
  /-- Challenge the address depth or the number of stored sibling roots. -/
  | shape
  /-- Give a preimage of the ordered child roots at the claimed failure. -/
  | preimage (candidate : α)
  /-- Challenge one stored subtree by its list index and one local tree challenge. -/
  | subtree (index : ℕ) (challenge : TreeChallenge α)

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- The local refutation test uses parsing, one map evaluation, or descent in
one of at most height-plus-one stored subtrees. -/
def failureRefutes (D : α → α × α) (leaf : List Bool → α) (h : ℕ)
    (r : FailureRecord α) : FailureChallenge α → Prop
  | .shape => r.parse = none ∨ h ≤ r.address.length
  | .preimage a => D a = (r.leftRoot, r.rightRoot)
  | .subtree index challenge =>
    match r.parse with
    | none => False
    | some f =>
      match (f.completedSubtrees h)[index]? with
      | none => False
      | some s => treeRefutes D (fun p => leaf (s.address ++ p)) s.height s.root challenge

omit [Fintype α] in
/-- Accepted subtree refutations have a linear-height index and address budget. -/
theorem failureRefutes_subtree_bounds (D : α → α × α) (leaf : List Bool → α)
    (h : ℕ) (r : FailureRecord α) (index : ℕ) (challenge : TreeChallenge α)
    (hc : failureRefutes D leaf h r (.subtree index challenge)) :
    index < h + 1 ∧ challenge.path.length ≤ h := by
  cases hparse : r.parse with
  | none => simp only [failureRefutes, hparse] at hc
  | some f =>
    cases hget : (f.completedSubtrees h)[index]? with
    | none => simp only [failureRefutes, hparse, hget] at hc
    | some s =>
      have hrefutes : treeRefutes D (fun p => leaf (s.address ++ p))
          s.height s.root challenge := by simpa only [failureRefutes, hparse, hget] using hc
      have hmem := List.mem_of_getElem? hget
      have hindex := (List.getElem?_eq_some_iff.mp hget).choose
      exact ⟨hindex.trans_le (TreeFailure.completedSubtrees_length_le h f),
        (treeRefutes_path_le D _ _ _ _ hrefutes).trans
          (TreeFailure.completedSubtree_height_le h f s hmem)⟩

/-- Exactly the valid first-failure records have no accepted local refutation. -/
theorem failureRecord_valid_iff_no_refutation (D : α → α × α) (leaf : List Bool → α)
    (h : ℕ) (r : FailureRecord α) :
    r.Valid D leaf h ↔ ∀ c, ¬ failureRefutes D leaf h r c := by
  constructor
  · intro hvalid c hc
    cases c with
    | shape =>
      rcases hc with hnone | hdepth
      · obtain ⟨f, hparse, _⟩ := hvalid
        rw [hnone] at hparse
        cases hparse
      · exact (not_le_of_gt (FailureRecord.Valid.shape D leaf h hvalid).1) hdepth
    | preimage a => exact FailureRecord.Valid.excludes D leaf h hvalid a hc
    | subtree index challenge =>
      obtain ⟨f, hparse, hf⟩ := hvalid
      change (match r.parse with
        | none => False
        | some g => match (g.completedSubtrees h)[index]? with
          | none => False
          | some s => treeRefutes D (fun p => leaf (s.address ++ p)) s.height s.root challenge)
        at hc
      rw [hparse] at hc
      dsimp only at hc
      cases hget : (f.completedSubtrees h)[index]? with
      | none => simp only [hget] at hc
      | some s =>
        rw [hget] at hc
        have hs := (TreeFailure.valid_iff_local D leaf h f).mp hf |>.2.2
        exact (treeComplete_iff_no_refutation D (fun p => leaf (s.address ++ p))
          s.height s.root).mp (hs s (List.mem_of_getElem? hget)) challenge hc
  · intro hnone
    cases hparse : r.parse with
    | none => exact False.elim (hnone .shape (Or.inl hparse))
    | some f =>
      have hfields := (FailureRecord.parse_eq_some_iff r f).mp hparse
      refine ⟨f, hparse, (TreeFailure.valid_iff_local D leaf h f).mpr ⟨?_, ?_, ?_⟩⟩
      · have hdepth : r.address.length < h := by
          by_contra hnot
          exact hnone .shape (Or.inr (Nat.le_of_not_gt hnot))
        simpa only [hfields] using hdepth
      · apply (leastPreimage_eq_none_iff D _).mpr
        intro a ha
        apply hnone (.preimage a)
        simpa only [failureRefutes, hfields] using ha
      · intro s hs
        apply (treeComplete_iff_no_refutation D (fun p => leaf (s.address ++ p))
          s.height s.root).mpr
        intro challenge hc
        obtain ⟨index, hget⟩ := List.mem_iff_getElem?.mp hs
        apply hnone (.subtree index challenge)
        change (match r.parse with
          | none => False
          | some g => match (g.completedSubtrees h)[index]? with
            | none => False
            | some t => treeRefutes D (fun p => leaf (t.address ++ p)) t.height t.root challenge)
        rw [hparse]
        dsimp only
        rw [hget]
        exact hc

/-- Every invalid record has a local shape, failure-preimage or completed-subtree refutation. -/
theorem invalidFailureRecord_iff_refutation (D : α → α × α) (leaf : List Bool → α)
    (h : ℕ) (r : FailureRecord α) :
    ¬ r.Valid D leaf h ↔ ∃ c, failureRefutes D leaf h r c := by
  classical
  constructor
  · intro hnot
    by_contra hnone
    apply hnot
    apply (failureRecord_valid_iff_no_refutation D leaf h r).mpr
    intro c hc
    exact hnone ⟨c, hc⟩
  · rintro ⟨c, hc⟩ hvalid
    exact (failureRecord_valid_iff_no_refutation D leaf h r).mp hvalid c hc

end RangeAvoidance
