import SchubertSandwich.Paper.PieriReverseTail

/-! # Job transpositions in the first d covers

The forced tail determines the relative first-phase product. It exchanges each
A,B pair and fixes the remaining positions. Minimal prefix cycle refinement
therefore puts each first-phase factor in one of those two-point cycles.
-/

noncomputable section

namespace Sandwich

open Permanents SchubertIntersections Schubert.FinPermutation

/-- The forced reverse tail determines the first-phase transposition product. -/
theorem pieriReverse_prefix_eq {m : ℕ} (a : AllocationIntervals m)
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m))
    (hend : monkPathVertex (pieriInitial a) edges (3 * (2 * m)) = pieriTarget a)
    (hcover : ∀ i, UpwardSwap (monkPathVertex (pieriInitial a) edges i.val) (edges i))
    (htail : pieriTailCrosses a edges) :
    transpositionPrefix edges (2 * m) = transpositionProduct (pieriJobEdges a 1) := by
  have hvertex : monkPathVertex (pieriInitial a) edges (2 * m) =
      monkPathVertex (pieriInitial a) (pieriForwardEdges a 1) (2 * m) := by
    refine Nat.decreasingInduction' (m := 2 * m) (n := 3 * (2 * m))
      (P := fun k => monkPathVertex (pieriInitial a) edges k =
        monkPathVertex (pieriInitial a) (pieriForwardEdges a 1) k)
      ?_ (by omega) (hend.trans (pieriForward_endpoint a 1).symm)
    intro k hkn hkm hnext
    let j : Fin (3 * (2 * m)) := ⟨k, hkn⟩
    let i : Fin (2 * (2 * m)) := ⟨k - 2 * m, by omega⟩
    have hi : (⟨2 * m + i.val, by have := i.isLt; omega⟩ : Fin (3 * (2 * m))) = j := by
      apply Fin.ext
      change 2 * m + (k - 2 * m) = k
      omega
    have hedge := (pieriReverse_tail_edges a edges hend hcover htail i).trans
      (pieriForwardEdges_last a 1 i).symm
    rw [hi] at hedge
    change monkPathVertex (pieriInitial a) edges (j.val + 1) =
      monkPathVertex (pieriInitial a) (pieriForwardEdges a 1) (j.val + 1) at hnext
    rw [monkPathVertex_succ _ _ j, monkPathVertex_succ _ _ j, hedge] at hnext
    exact mul_right_cancel hnext
  exact mul_left_cancel ((monkPathVertex_prefix (pieriInitial a) edges (2 * m)).symm.trans
    (hvertex.trans ((pieriForward_first_vertex a 1 (2 * m) le_rfl).trans
      (monkPathVertex_product (pieriInitial a) (pieriJobEdges a 1)))))

private theorem jobProduct_opening {m : ℕ} (a : AllocationIntervals m)
    (job : Fin (2 * m)) :
    transpositionProduct (pieriJobEdges a 1) (pieriOpening a job) = pieriClosing a job := by
  apply (pieriInitial a).injective
  exact (congrArg (fun P => P (pieriOpening a job))
    (monkPathVertex_product (pieriInitial a) (pieriJobEdges a 1))).symm.trans
      (pieriJobPhase_opening a 1 job)

private theorem jobProduct_closing {m : ℕ} (a : AllocationIntervals m)
    (job : Fin (2 * m)) :
    transpositionProduct (pieriJobEdges a 1) (pieriClosing a job) = pieriOpening a job := by
  apply (pieriInitial a).injective
  exact (congrArg (fun P => P (pieriClosing a job))
    (monkPathVertex_product (pieriInitial a) (pieriJobEdges a 1))).symm.trans
      (pieriJobPhase_closing a 1 job)

private theorem jobProduct_intermediate {m : ℕ} (a : AllocationIntervals m)
    (job : Fin (2 * m)) :
    transpositionProduct (pieriJobEdges a 1) (pieriIntermediate a job) =
      pieriIntermediate a job := by
  apply (pieriInitial a).injective
  exact (congrArg (fun P => P (pieriIntermediate a job))
    (monkPathVertex_product (pieriInitial a) (pieriJobEdges a 1))).symm.trans
      (pieriJobPhase_intermediate a 1 job _ le_rfl)

private theorem jobProduct_other {m : ℕ} (a : AllocationIntervals m)
    (event : Fin 1 ⊕ ((Fin m × Fin 3) ⊕ (Fin (2 * m) × Fin 3))) :
    transpositionProduct (pieriJobEdges a 1) (pieriNumbering a (.inr event)) =
      pieriNumbering a (.inr event) := by
  apply (pieriInitial a).injective
  exact (congrArg (fun P => P (pieriNumbering a (.inr event)))
    (monkPathVertex_product (pieriInitial a) (pieriJobEdges a 1))).symm.trans
      (pieriJobPhase_other a 1 event _ le_rfl)

private theorem jobProduct_involution {m : ℕ} (a : AllocationIntervals m)
    (p : Fin (pieriRank m)) :
    transpositionProduct (pieriJobEdges a 1)
      (transpositionProduct (pieriJobEdges a 1) p) = p := by
  obtain ⟨event, rfl⟩ := (pieriNumbering a).surjective p
  rcases event with ⟨job, tag⟩ | event
  · fin_cases tag
    · change transpositionProduct (pieriJobEdges a 1)
        (transpositionProduct (pieriJobEdges a 1) (pieriOpening a job)) = pieriOpening a job
      rw [jobProduct_opening, jobProduct_closing]
    · change transpositionProduct (pieriJobEdges a 1)
        (transpositionProduct (pieriJobEdges a 1) (pieriIntermediate a job)) =
          pieriIntermediate a job
      rw [jobProduct_intermediate, jobProduct_intermediate]
    · change transpositionProduct (pieriJobEdges a 1)
        (transpositionProduct (pieriJobEdges a 1) (pieriClosing a job)) = pieriClosing a job
      rw [jobProduct_closing, jobProduct_opening]
  · rw [jobProduct_other, jobProduct_other]

/-- Each first-phase factor is one of the original A,B job transpositions. -/
theorem pieriReverse_first_edge {m : ℕ} (a : AllocationIntervals m)
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m))
    (hend : monkPathVertex (pieriInitial a) edges (3 * (2 * m)) = pieriTarget a)
    (hcover : ∀ i, UpwardSwap (monkPathVertex (pieriInitial a) edges i.val) (edges i))
    (htail : pieriTailCrosses a edges) (i : Fin (2 * m)) :
    ∃ job, edges ⟨i.val, by have := i.isLt; omega⟩ =
      (pieriOpening a job, pieriClosing a job) := by
  let j : Fin (3 * (2 * m)) := ⟨i.val, by have := i.isLt; omega⟩
  have hm : 3 * (2 * m) ≤ pieriRank m := by dsimp only [pieriRank]; omega
  have hp := pieriChain_product a edges hend
  have hc : permutationCycleCount (transpositionProduct edges) =
      pieriRank m - 3 * (2 * m) := hp ▸ pieriRelative_cycleCount a
  have hs := transpositionPrefix_sameCycle edges (fun i => (hcover i).1.ne) hm hc j
  have hs' := transpositionPrefix_refines edges (fun i => (hcover i).1.ne) hm hc
    (by have := i.isLt; dsimp only [j]; omega : j.val + 1 ≤ 2 * m) (by omega) hs
  rw [pieriReverse_prefix_eq a edges hend hcover htail] at hs'
  have he := (sameCycle_involution_iff _ (jobProduct_involution a) _ _).mp hs'
  have he' : (edges j).2 = transpositionProduct (pieriJobEdges a 1) (edges j).1 :=
    he.resolve_left (hcover j).1.ne.symm
  obtain ⟨event, hevent⟩ := (pieriNumbering a).surjective (edges j).1
  rcases event with ⟨job, tag⟩ | event
  · fin_cases tag
    · have hleft : (edges j).1 = pieriOpening a job := hevent.symm
      rw [hleft, jobProduct_opening] at he'
      exact ⟨job, Prod.ext hleft he'⟩
    · have hleft : (edges j).1 = pieriIntermediate a job := hevent.symm
      rw [hleft, jobProduct_intermediate] at he'
      exact False.elim ((hcover j).1.ne (hleft.trans he'.symm))
    · have hleft : (edges j).1 = pieriClosing a job := hevent.symm
      rw [hleft, jobProduct_closing] at he'
      have hbad := (hcover j).1
      rw [hleft, he'] at hbad
      exact False.elim ((pieriOpening_lt_closing a job).not_gt hbad)
  · rw [← hevent, jobProduct_other] at he'
    exact False.elim ((hcover j).1.ne (hevent.symm.trans he'.symm))

end Sandwich
