import SchubertSandwich.RangeAvoidance.UniformTreeRecordValidity
import SchubertSandwich.RangeAvoidance.FailureRecordRefutations

/-!
# Bounded level refutations of the fixed tree wire

Every decoded record already has one sibling per right turn. Its remaining failures are a bad
canonical format, a noninternal address, a preimage of the failed pair, or a local challenge.
-/

namespace RangeAvoidance

/-- One natural level, side, path and candidate check every kind of tree-wire invalidity. -/
def failureCodeRefutes {m : ℕ}
    (D : List.Vector Bool m → List.Vector Bool m × List.Vector Bool m)
    (code : List Bool) (level : ℕ) (side : Bool) (path : List Bool)
    (candidate : List.Vector Bool m) : Prop :=
  let H := 2 * m + 1
  let r := decodeFailureRecord m H code
  ¬CanonicalFailureCode m H code ∨ H ≤ r.address.length ∨
    D candidate = (r.leftRoot, r.rightRoot) ∨
    (failureSubtreePosition r level side ∧
      (treeRefutes D (fun p => pairTreeLeaf m (failureSubtreePath r level side ++ p))
        (failureSubtreeHeight H level) (failureSubtreeRoot (zeroWord m) r level side)
        (.leaf path) ∨
       treeRefutes D (fun p => pairTreeLeaf m (failureSubtreePath r level side ++ p))
        (failureSubtreeHeight H level) (failureSubtreeRoot (zeroWord m) r level side)
        (.parent path candidate)))

/-- Every genuine stored-subtree level is bounded by the failure address length. -/
theorem failureSubtreePosition_level_le {α : Type*} {r : FailureRecord α}
    {level : ℕ} {side : Bool} (h : failureSubtreePosition r level side) :
    level ≤ r.address.length := by
  rcases h with h | ⟨h, _, _⟩ <;> omega

/-- Valid first-record wires have no accepted level-and-path refutation. -/
theorem EncodedFailureValid.no_refutation {m : ℕ}
    {D : List.Vector Bool m → List.Vector Bool m × List.Vector Bool m} {code : List Bool}
    (hvalid : EncodedFailureValid D code) (level : ℕ) (side : Bool) (path : List Bool)
    (candidate : List.Vector Bool m) : ¬failureCodeRefutes D code level side path candidate := by
  intro hbad
  have hlocal := (FailureRecord.valid_iff_levels (zeroWord m) D (pairTreeLeaf m)
    (2 * m + 1) _ (decodeFailureRecord_shape m (2 * m + 1) code)).mp hvalid.2
  rcases hbad with hformat | hdepth | hpreimage | ⟨hposition, hleaf | hparent⟩
  · exact hformat hvalid.1
  · omega
  · exact hlocal.2.1 candidate hpreimage
  · exact (treeComplete_iff_no_refutation D _ _ _).mp
      (hlocal.2.2 level side hposition) (.leaf path) hleaf
  · exact (treeComplete_iff_no_refutation D _ _ _).mp
      (hlocal.2.2 level side hposition) (.parent path candidate) hparent

/-- Exactly invalid tree wires have a polynomial-size level, path and candidate refutation. -/
theorem encodedFailureInvalid_iff_refutation {m : ℕ}
    (D : List.Vector Bool m → List.Vector Bool m × List.Vector Bool m) (code : List Bool) :
    ¬EncodedFailureValid D code ↔
      ∃ level, level ≤ 2 * m + 1 ∧ ∃ side path, path.length ≤ 2 * m + 1 ∧
        ∃ candidate, failureCodeRefutes D code level side path candidate := by
  classical
  constructor
  · intro hinvalid
    let r := decodeFailureRecord m (2 * m + 1) code
    by_cases hformat : CanonicalFailureCode m (2 * m + 1) code
    · by_cases hdepth : r.address.length < 2 * m + 1
      · have hnot : ¬r.Valid D (pairTreeLeaf m) (2 * m + 1) :=
          fun h => hinvalid ⟨hformat, h⟩
        by_cases hpreimage : ∀ a, D a ≠ (r.leftRoot, r.rightRoot)
        · have hsubtree : ¬∀ level side, failureSubtreePosition r level side →
              treeValid D (fun p => pairTreeLeaf m (failureSubtreePath r level side ++ p))
                (failureSubtreeHeight (2 * m + 1) level)
                (.complete (failureSubtreeRoot (zeroWord m) r level side)) := by
            intro h
            exact hnot ((FailureRecord.valid_iff_levels (zeroWord m) D (pairTreeLeaf m)
              (2 * m + 1) r (decodeFailureRecord_shape m (2 * m + 1) code)).mpr
                ⟨hdepth, hpreimage, h⟩)
          obtain ⟨level, side, hposition, hbad⟩ := by
            simpa only [not_forall, not_imp] using hsubtree
          obtain ⟨challenge, hchallenge⟩ := (exists_treeRefutation_iff D _ _ _).mpr hbad
          have hlevel := failureSubtreePosition_level_le hposition
          have hpath := treeRefutes_path_le D _ _ _ challenge hchallenge
          have hheight : failureSubtreeHeight (2 * m + 1) level ≤ 2 * m + 1 := by
            unfold failureSubtreeHeight
            omega
          cases challenge with
          | leaf path =>
            exact ⟨level, by omega, side, path, hpath.trans hheight, zeroWord m,
              Or.inr (Or.inr (Or.inr ⟨hposition, Or.inl hchallenge⟩))⟩
          | parent path candidate =>
            exact ⟨level, by omega, side, path, hpath.trans hheight, candidate,
              Or.inr (Or.inr (Or.inr ⟨hposition, Or.inr hchallenge⟩))⟩
        · obtain ⟨candidate, hcandidate⟩ := by simpa only [not_forall, not_not] using hpreimage
          exact ⟨0, by omega, false, [], by simp, candidate,
            Or.inr (Or.inr (Or.inl hcandidate))⟩
      · exact ⟨0, by omega, false, [], by simp, zeroWord m,
          Or.inr (Or.inl (Nat.le_of_not_gt hdepth))⟩
    · exact ⟨0, by omega, false, [], by simp, zeroWord m, Or.inl hformat⟩
  · rintro ⟨level, _, side, path, _, candidate, hbad⟩ hvalid
    exact hvalid.no_refutation level side path candidate hbad

end RangeAvoidance
