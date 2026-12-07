import SchubertSandwich.Paper.PieriPositions

/-! # Cut and endpoint laws of the Pieri position scan

The two dummies before a site cut and the dummy after its closing jobs separate all cuts by
three positions. A job crosses exactly the cuts belonging to its allowed interval.
-/

noncomputable section

namespace Sandwich

open Permanents

/-- The first dummy of every marked triple precedes its marked middle dummy. -/
theorem pieriCut_before {m : ℕ} (a : AllocationIntervals m) (index : PieriCutIndex m) :
    pieriNumbering a (pieriCutDummy index 0) < pieriCutPosition a index := by
  apply (pieriNumbering_lt_iff a _ _).mpr
  cases index with
  | inl site =>
      apply pieriEventKey_local_lt a _ _
      · rfl
      · change (0 : ℕ) < 1
        decide
  | inr job =>
      apply pieriEventKey_local_lt a _ _
      · rfl
      · change 3 * job.val + 0 < 3 * job.val + 1
        omega

/-- The final dummy of a marked triple follows its middle dummy. -/
theorem pieriCut_after {m : ℕ} (a : AllocationIntervals m) (index : PieriCutIndex m) :
    pieriCutPosition a index < pieriNumbering a (pieriCutDummy index 2) := by
  apply (pieriNumbering_lt_iff a _ _).mpr
  cases index with
  | inl site =>
      apply pieriEventKey_block_lt a _ _
      change 4 * site.val + 1 < 4 * site.val + 3
      omega
  | inr job =>
      apply pieriEventKey_local_lt a _ _
      · rfl
      · change 3 * job.val + 1 < 3 * job.val + 2
        omega

/-- The final marked position h lies after every cut's final dummy. -/
theorem pieriCut_after_lt_final {m : ℕ} (a : AllocationIntervals m) (index : PieriCutIndex m) :
    pieriNumbering a (pieriCutDummy index 2) < pieriFinal a := by
  apply (pieriNumbering_lt_iff a _ _).mpr
  apply pieriEventKey_block_lt a _ _
  cases index with
  | inl site => change 4 * site.val + 3 < 4 * m + 2; have := site.isLt; omega
  | inr job => change 4 * m + 1 < 4 * m + 2; omega

/-- Each cut has a preceding position and two following positions. -/
theorem pieriCut_bounds {m : ℕ} (a : AllocationIntervals m) (index : PieriCutIndex m) :
    0 < (pieriCutPosition a index).val ∧ (pieriCutPosition a index).val + 2 < pieriRank m := by
  have hbefore := pieriCut_before a index
  have hafter := pieriCut_after a index
  have hfinal := pieriCut_after_lt_final a index
  have hlast := (pieriFinal a).isLt
  constructor <;> omega

/-- The cut after the marked position is an adjacent-reflection index. -/
def pieriCut {m : ℕ} (a : AllocationIntervals m) (index : PieriCutIndex m) :
    Fin (pieriRank m - 1) :=
  ⟨(pieriCutPosition a index).val, by have := (pieriCut_bounds a index).2; omega⟩

/-- Even the first cut has a nonzero zero-based index, as required for a column of height two. -/
theorem pieriCut_pos {m : ℕ} (a : AllocationIntervals m) (index : PieriCutIndex m) :
    0 < (pieriCut a index).val := (pieriCut_bounds a index).1

private theorem after_before {m : ℕ} (a : AllocationIntervals m) (left right : PieriCutIndex m)
    (h : finSumFinEquiv left < finSumFinEquiv right) :
    pieriNumbering a (pieriCutDummy left 2) < pieriNumbering a (pieriCutDummy right 0) := by
  apply (pieriNumbering_lt_iff a _ _).mpr
  cases left with
  | inl i =>
      cases right with
      | inl j =>
          apply pieriEventKey_block_lt a _ _
          change i.val < j.val at h
          change 4 * i.val + 3 < 4 * j.val + 1
          omega
      | inr j =>
          apply pieriEventKey_block_lt a _ _
          change 4 * i.val + 3 < 4 * m + 1
          have := i.isLt
          omega
  | inr i =>
      cases right with
      | inl j =>
          change m + i.val < j.val at h
          have := j.isLt
          omega
      | inr j =>
          apply pieriEventKey_local_lt a _ _
          · rfl
          · change m + i.val < m + j.val at h
            change 3 * i.val + 2 < 3 * j.val + 0
            omega

/-- Consecutive or more distant marked cuts are separated by at least three positions. -/
theorem pieriCuts_separated {m : ℕ} (a : AllocationIntervals m) (left right : PieriCutIndex m)
    (h : finSumFinEquiv left < finSumFinEquiv right) :
    (pieriCut a left).val + 3 ≤ (pieriCut a right).val := by
  have h₁ := pieriCut_after a left
  have h₂ := after_before a left right h
  have h₃ := pieriCut_before a right
  change (pieriCutPosition a left).val + 3 ≤ (pieriCutPosition a right).val
  omega

/-- An opening lies to the left of a site cut exactly when the job has already started. -/
theorem pieriOpening_le_cut_iff {m : ℕ} (a : AllocationIntervals m)
    (job : Fin (2 * m)) (site : Fin m) :
    pieriOpening a job ≤ pieriCutPosition a (.inl site) ↔ a.left job ≤ site := by
  constructor
  · intro h
    by_contra hnot
    have hrev : pieriCutPosition a (.inl site) < pieriOpening a job := by
      apply (pieriNumbering_lt_iff a _ _).mpr
      apply pieriEventKey_block_lt a _ _
      change 4 * site.val + 1 < 4 * (a.left job).val
      change ¬(a.left job).val ≤ site.val at hnot
      omega
    exact h.not_gt hrev
  · intro h
    apply le_of_lt
    apply (pieriNumbering_lt_iff a _ _).mpr
    apply pieriEventKey_block_lt a _ _
    change 4 * (a.left job).val < 4 * site.val + 1
    change (a.left job).val ≤ site.val at h
    omega

/-- A closing lies after a site cut exactly when the job has not yet ended. -/
theorem pieriCut_lt_closing_iff {m : ℕ} (a : AllocationIntervals m)
    (job : Fin (2 * m)) (site : Fin m) :
    pieriCutPosition a (.inl site) < pieriClosing a job ↔ site ≤ a.right job := by
  constructor
  · intro h
    by_contra hnot
    have hrev : pieriClosing a job < pieriCutPosition a (.inl site) := by
      apply (pieriNumbering_lt_iff a _ _).mpr
      apply pieriEventKey_block_lt a _ _
      change 4 * (a.right job).val + 2 < 4 * site.val + 1
      change ¬site.val ≤ (a.right job).val at hnot
      omega
    exact h.asymm hrev
  · intro h
    apply (pieriNumbering_lt_iff a _ _).mpr
    apply pieriEventKey_block_lt a _ _
    change 4 * site.val + 1 < 4 * (a.right job).val + 2
    change site.val ≤ (a.right job).val at h
    omega

/-- Crossing a site cut is precisely the original interval eligibility test. -/
theorem pieriJob_crosses_iff {m : ℕ} (a : AllocationIntervals m)
    (job : Fin (2 * m)) (site : Fin m) :
    pieriOpening a job ≤ pieriCutPosition a (.inl site) ∧
      pieriCutPosition a (.inl site) < pieriClosing a job ↔ a.allowed job site := by
  rw [pieriOpening_le_cut_iff, pieriCut_lt_closing_iff]
  rfl

end Sandwich
