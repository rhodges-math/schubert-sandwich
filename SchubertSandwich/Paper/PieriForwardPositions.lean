import SchubertSandwich.Paper.PieriForwardEdges

/-! # Position inequalities for the forward Pieri word

Each opening precedes its closing, every closing precedes every G mark, and
all G marks precede every appended cut. The final position follows those cuts.
-/

noncomputable section

namespace Sandwich

open Permanents

/-- A job's interval endpoints occur in increasing position order. -/
theorem pieriOpening_lt_closing {m : ℕ} (a : AllocationIntervals m) (job : Fin (2 * m)) :
    pieriOpening a job < pieriClosing a job := by
  have h := (pieriJob_crosses_iff a job (a.left job)).mpr ⟨le_rfl, a.ordered job⟩
  exact lt_of_le_of_lt h.1 h.2

/-- Every closing mark occurs before every appended G mark. -/
theorem pieriClosing_lt_intermediate {m : ℕ} (a : AllocationIntervals m)
    (job other : Fin (2 * m)) : pieriClosing a job < pieriIntermediate a other := by
  apply (pieriNumbering_lt_iff a _ _).mpr
  apply pieriEventKey_block_lt a _ _
  change 4 * (a.right job).val + 2 < 4 * m
  have := (a.right job).isLt
  omega

/-- Every G mark precedes every appended tail cut. -/
theorem pieriIntermediate_lt_tailCut {m : ℕ} (a : AllocationIntervals m)
    (job cutJob : Fin (2 * m)) : pieriIntermediate a job < pieriCutPosition a (.inr cutJob) := by
  apply (pieriNumbering_lt_iff a _ _).mpr
  apply pieriEventKey_block_lt a _ _
  change 4 * m < 4 * m + 1
  omega

/-- Every appended cut precedes the final position. -/
theorem pieriTailCut_lt_final {m : ℕ} (a : AllocationIntervals m) (job : Fin (2 * m)) :
    pieriCutPosition a (.inr job) < pieriFinal a :=
  lt_trans (pieriCut_after a (.inr job)) (pieriCut_after_lt_final a (.inr job))

/-- Every G mark precedes the final position. -/
theorem pieriIntermediate_lt_final {m : ℕ} (a : AllocationIntervals m) (job : Fin (2 * m)) :
    pieriIntermediate a job < pieriFinal a :=
  lt_trans (pieriIntermediate_lt_tailCut a job job) (pieriTailCut_lt_final a job)

/-- Every closing mark precedes the final position. -/
theorem pieriClosing_lt_final {m : ℕ} (a : AllocationIntervals m) (job : Fin (2 * m)) :
    pieriClosing a job < pieriFinal a :=
  lt_trans (pieriClosing_lt_intermediate a job job) (pieriIntermediate_lt_final a job)

/-- All positions in the disjoint first-phase job swaps are different. -/
theorem pieriJobEndpoints_injective {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) :
    Function.Injective (SchubertIntersections.transpositionEndpoint (pieriJobEdges a order)) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have hN : pieriNumbering a (.inl (order i, if b then 2 else 0)) =
      pieriNumbering a (.inl (order j, if c then 2 else 0)) := by
    cases b <;> cases c
    · simpa [SchubertIntersections.transpositionEndpoint, pieriJobEdges,
        pieriOpening, pieriClosing] using h
    · simp [SchubertIntersections.transpositionEndpoint, pieriJobEdges,
        pieriOpening, pieriClosing] at h
    · simp [SchubertIntersections.transpositionEndpoint, pieriJobEdges,
        pieriOpening, pieriClosing] at h
    · simpa [SchubertIntersections.transpositionEndpoint, pieriJobEdges,
        pieriOpening, pieriClosing] using h
  have hpair := Sum.inl.inj ((pieriNumbering a).injective hN)
  have hjob := congrArg Prod.fst hpair
  have htag := congrArg Prod.snd hpair
  apply Prod.ext (order.injective hjob)
  cases b <;> cases c
  · rfl
  · exact (by decide : (0 : Fin 3) ≠ 2) htag |>.elim
  · exact (by decide : (2 : Fin 3) ≠ 0) htag |>.elim
  · rfl

end Sandwich
