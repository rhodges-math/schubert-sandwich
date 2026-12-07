import SchubertSandwich.Paper.PieriForwardLength
import SchubertSandwich.Permutations.Statistics.CycleListCount

/-! # Cycle restrictions on reverse Pieri chains

The relative target is one marked cycle and has minimal transposition length.
Consequently the endpoints of every factor belong to that cycle. Beyond any
appended cut, its only marked position is the head h.
-/

noncomputable section

namespace Sandwich

open Permanents SchubertIntersections Schubert.FinPermutation

/-- Every final cover crosses at least one of the appended job cuts. -/
def pieriTailCrosses {m : ℕ} (a : AllocationIntervals m)
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m)) : Prop :=
  ∀ i : Fin (2 * (2 * m)), ∃ job : Fin (2 * m),
    (edges ⟨2 * m + i.val, by have := i.isLt; omega⟩).1 ≤
        pieriCutPosition a (.inr job) ∧
      pieriCutPosition a (.inr job) <
        (edges ⟨2 * m + i.val, by have := i.isLt; omega⟩).2

/-- The cycle endpoint fixes the product of every proposed chain word. -/
theorem pieriChain_product {m : ℕ} (a : AllocationIntervals m)
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m))
    (hend : monkPathVertex (pieriInitial a) edges (3 * (2 * m)) = pieriTarget a) :
    transpositionProduct edges = (pieriInitial a)⁻¹ * pieriTarget a := by
  have he := (monkPathVertex_product (pieriInitial a) edges).symm.trans hend
  have h := congrArg (fun p => (pieriInitial a)⁻¹ * p) he
  simpa only [← mul_assoc, inv_mul_cancel, one_mul] using h

/-- The relative cycle has exactly 3d fewer cycle classes than the identity. -/
theorem pieriRelative_cycleCount {m : ℕ} (a : AllocationIntervals m) :
    permutationCycleCount ((pieriInitial a)⁻¹ * pieriTarget a) =
      pieriRank m - 3 * (2 * m) := by
  let tail := (List.ofFn (pieriCycleTailEvent m)).map (pieriNumbering a)
  have hn : (pieriFinal a :: tail).Nodup := pieriPositionCycle_nodup a
  have h := cycleCount_formPerm (pieriFinal a) tail hn
  rw [pieriInitial_inv_target]
  change permutationCycleCount ((pieriFinal a :: tail).formPerm) = _
  simpa only [tail, List.length_map, List.length_ofFn, Nat.mul_comm] using h

/-- Every factor of a saturated endpoint word joins positions in the final marked cycle. -/
theorem pieriChain_sameCycle {m : ℕ} (a : AllocationIntervals m)
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m))
    (hend : monkPathVertex (pieriInitial a) edges (3 * (2 * m)) = pieriTarget a)
    (hcover : ∀ i, UpwardSwap (monkPathVertex (pieriInitial a) edges i.val) (edges i))
    (i : Fin (3 * (2 * m))) :
    Equiv.Perm.SameCycle ((pieriInitial a)⁻¹ * pieriTarget a) (edges i).1 (edges i).2 := by
  have hp := pieriChain_product a edges hend
  have hm : 3 * (2 * m) ≤ pieriRank m := by dsimp only [pieriRank]; omega
  have hc : permutationCycleCount (transpositionProduct edges) =
      pieriRank m - 3 * (2 * m) := hp ▸ pieriRelative_cycleCount a
  have h := sameCycle_of_minimal_cycleCount edges (fun j => (hcover j).1.ne) hm hc i
  rwa [hp] at h

/-- Both endpoints of each saturated factor occur in the prescribed marked cycle. -/
theorem pieriChain_mem_cycle {m : ℕ} (a : AllocationIntervals m)
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m))
    (hend : monkPathVertex (pieriInitial a) edges (3 * (2 * m)) = pieriTarget a)
    (hcover : ∀ i, UpwardSwap (monkPathVertex (pieriInitial a) edges i.val) (edges i))
    (i : Fin (3 * (2 * m))) :
    (edges i).1 ∈ pieriPositionCycle a ∧ (edges i).2 ∈ pieriPositionCycle a := by
  have hs := pieriChain_sameCycle a edges hend hcover i
  rw [pieriInitial_inv_target] at hs
  constructor
  · by_contra hn
    exact (hcover i).1.ne (hs.eq_of_left (List.formPerm_apply_of_notMem hn))
  · by_contra hn
    exact (hcover i).1.ne (hs.eq_of_right (List.formPerm_apply_of_notMem hn))

private theorem job_before_tail {m : ℕ} (a : AllocationIntervals m)
    (job : Fin (2 * m)) (tag : Fin 3) (cutJob : Fin (2 * m)) :
    pieriNumbering a (.inl (job, tag)) < pieriCutPosition a (.inr cutJob) := by
  fin_cases tag
  · exact lt_trans (pieriOpening_lt_closing a job)
      (lt_trans (pieriClosing_lt_intermediate a job job)
        (pieriIntermediate_lt_tailCut a job cutJob))
  · exact pieriIntermediate_lt_tailCut a job cutJob
  · exact lt_trans (pieriClosing_lt_intermediate a job job)
      (pieriIntermediate_lt_tailCut a job cutJob)

/-- Each final factor of a chain crossing the appended cuts has h as its right endpoint. -/
theorem pieriChain_tail_head {m : ℕ} (a : AllocationIntervals m)
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m))
    (hend : monkPathVertex (pieriInitial a) edges (3 * (2 * m)) = pieriTarget a)
    (hcover : ∀ i, UpwardSwap (monkPathVertex (pieriInitial a) edges i.val) (edges i))
    (htail : pieriTailCrosses a edges) (i : Fin (2 * (2 * m))) :
    (edges ⟨2 * m + i.val, by have := i.isLt; omega⟩).2 = pieriFinal a := by
  obtain ⟨cutJob, _, hcut⟩ := htail i
  have hm := (pieriChain_mem_cycle a edges hend hcover
    ⟨2 * m + i.val, by have := i.isLt; omega⟩).2
  obtain ⟨event, hevent, heq⟩ := List.mem_map.mp hm
  simp only [pieriCycleList, List.mem_cons, List.mem_ofFn] at hevent
  rcases hevent with hhead | ⟨j, hj⟩
  · subst event
    exact heq.symm
  · subst event
    rw [← heq] at hcut
    exact False.elim ((job_before_tail a _ _ cutJob).not_gt hcut)

end Sandwich
