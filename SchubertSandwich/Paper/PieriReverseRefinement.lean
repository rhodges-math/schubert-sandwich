import SchubertSandwich.Paper.PieriReverseChain
import SchubertSandwich.Paper.PieriReverseRigidity

/-! # Endpoint sequences refine to the rigid Pieri word

The covers chosen from every column step cross its cut. Their final blocks
therefore satisfy the tail hypothesis of chain rigidity. The even vertices
recover the original endpoint sequence exactly.
-/

noncomputable section

namespace Sandwich

open Permanents SchubertIntersections Schubert.FinPermutation

/-- Refining a column endpoint sequence satisfies the appended-cut condition. -/
theorem pieriSequenceEdges_tailCrosses {m : ℕ} (a : AllocationIntervals m)
    (sequence : ColumnPieriSequence (pieriCuts a) (pieriInitial a) (pieriTarget a)) :
    pieriTailCrosses a (pieriSequenceEdges a sequence) := by
  intro i
  let job : Fin (2 * m) := ⟨i.val / 2, by have := i.isLt; omega⟩
  let j : Fin (pieriCuts a).length := ⟨(2 * m + i.val) / 2, by
    have hlen := pieriCuts_length a; have := i.isLt; omega⟩
  have hj : j.val = m + job.val := by dsimp only [j, job]; omega
  have hget : (pieriCuts a).get j = pieriCut a (.inr job) := by
    have hidx : j = (⟨m + job.val, by
        rw [pieriCuts_length]; have := job.isLt; omega⟩ : Fin (pieriCuts a).length) :=
      Fin.ext hj
    exact (congrArg (pieriCuts a).get hidx).trans (pieriCuts_get_tail a job)
  have h := pieriSequenceEdges_monkStep a sequence
    ⟨2 * m + i.val, by have := i.isLt; omega⟩
  change MonkStep ((pieriCuts a).get j) _ _ at h
  rw [hget] at h
  exact ⟨job, h.2.1, h.2.2.1⟩

/-- Every endpoint sequence is the even-vertex sequence of some rigid job order. -/
theorem pieriSequence_order {m : ℕ} (a : AllocationIntervals m) (hm : 0 < m)
    (sequence : ColumnPieriSequence (pieriCuts a) (pieriInitial a) (pieriTarget a)) :
    ∃ order : Equiv.Perm (Fin (2 * m)),
      pieriSequenceEdges a sequence = pieriForwardEdges a order ∧
      ∀ j : Fin ((pieriCuts a).length + 1),
        sequence.val j =
          monkPathVertex (pieriInitial a) (pieriForwardEdges a order) (2 * j.val) := by
  obtain ⟨order, he⟩ := pieriReverse_word a hm (pieriSequenceEdges a sequence)
    (pieriSequenceEdges_endpoint a sequence) (pieriSequenceEdges_cover a sequence)
    (pieriSequenceEdges_tailCrosses a sequence)
  refine ⟨order, he, ?_⟩
  intro j
  have hv := pieriSequenceEdges_vertex a sequence j.val (by have := j.isLt; omega)
  rw [he] at hv
  exact hv.symm

/-- The jobs in a refined first-phase pair are allowed at that pair's site. -/
theorem pieriSequence_order_allowed {m : ℕ} (a : AllocationIntervals m)
    (sequence : ColumnPieriSequence (pieriCuts a) (pieriInitial a) (pieriTarget a))
    (order : Equiv.Perm (Fin (2 * m)))
    (he : pieriSequenceEdges a sequence = pieriForwardEdges a order) (i : Fin (2 * m)) :
    a.allowed (order i) ⟨i.val / 2, by have := i.isLt; omega⟩ := by
  let site : Fin m := ⟨i.val / 2, by have := i.isLt; omega⟩
  let j : Fin (pieriCuts a).length := ⟨i.val / 2, by
    have hlen := pieriCuts_length a; have := i.isLt; omega⟩
  have hget : (pieriCuts a).get j = pieriCut a (.inl site) := by
    have hidx : j = (⟨site.val, by rw [pieriCuts_length]; have := site.isLt; omega⟩ :
        Fin (pieriCuts a).length) := Fin.ext rfl
    exact (congrArg (pieriCuts a).get hidx).trans (pieriCuts_get_site a site)
  have h := pieriSequenceEdges_monkStep a sequence ⟨i.val, by have := i.isLt; omega⟩
  change MonkStep ((pieriCuts a).get j) _ _ at h
  rw [hget, he, pieriForwardEdges_first a order i] at h
  apply (pieriJob_crosses_iff a (order i) site).mp
  exact ⟨h.2.1, h.2.2.1⟩

end Sandwich
