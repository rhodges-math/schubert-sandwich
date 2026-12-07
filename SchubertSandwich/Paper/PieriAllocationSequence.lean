import SchubertSandwich.Paper.PieriAllocationOrder

/-! # Column endpoint sequences from allocations

The two jobs at each site give disjoint covers across its cut. Their unordered
pair determines the next endpoint. The fixed descending G,B continuation
provides all remaining column endpoints.
-/

noncomputable section

namespace Sandwich

open Permanents SchubertIntersections Schubert.FinPermutation

/-- The two fixed job slots of an allocated site form a column step. -/
theorem pieriAllocation_site_step {m : ℕ} (a : AllocationIntervals m)
    (assignment : a.Allocation) (site : Fin m) :
    ColumnPieriStep (pieriCut a (.inl site))
      (monkPathVertex (pieriInitial a) (pieriForwardEdges a (pieriAllocationOrder a assignment))
        (2 * site.val))
      (monkPathVertex (pieriInitial a) (pieriForwardEdges a (pieriAllocationOrder a assignment))
        (2 * site.val + 2)) := by
  let order := pieriAllocationOrder a assignment
  let i : Fin (2 * m) := ⟨2 * site.val, by have := site.isLt; omega⟩
  let j : Fin (2 * m) := ⟨2 * site.val + 1, by have := site.isLt; omega⟩
  let ii : Fin (3 * (2 * m)) := ⟨i.val, by have := i.isLt; omega⟩
  let jj : Fin (3 * (2 * m)) := ⟨j.val, by have := j.isLt; omega⟩
  have hfirst := pieriForward_job_monkStep a order i site
    (pieriAllocationOrder_pair_allowed a assignment site 0)
  have hsecond := pieriForward_job_monkStep a order j site
    (pieriAllocationOrder_pair_allowed a assignment site 1)
  have hs := monkPathVertex_succ (pieriInitial a) (pieriForwardEdges a order) ii
  have ht := monkPathVertex_succ (pieriInitial a) (pieriForwardEdges a order) jj
  refine ⟨pieriForwardEdges a order ii, pieriForwardEdges a order jj,
    hfirst, ?_, ?_, ?_⟩
  · rw [← hs]
    exact hsecond
  · rw [pieriForwardEdges_first a order i, pieriForwardEdges_first a order j]
    intro heq
    have hp : (order i, (0 : Fin 3)) = (order j, (0 : Fin 3)) :=
      Sum.inl.inj ((pieriNumbering a).injective heq)
    have hij := order.injective (congrArg Prod.fst hp)
    have hv := congrArg Fin.val hij
    dsimp only [i, j] at hv
    omega
  · rw [hs] at ht
    exact ht

/-- Assign an endpoint after every site pair and every prescribed final pair. -/
def pieriAllocationSequence {m : ℕ} (a : AllocationIntervals m) (assignment : a.Allocation) :
    ColumnPieriSequence (pieriCuts a) (pieriInitial a) (pieriTarget a) := by
  let order := pieriAllocationOrder a assignment
  refine ⟨fun j => monkPathVertex (pieriInitial a) (pieriForwardEdges a order) (2 * j.val),
    ?_, ?_, ?_⟩
  · simp only [Fin.val_zero, Nat.mul_zero, monkPathVertex_zero]
  · change monkPathVertex (pieriInitial a) (pieriForwardEdges a order)
      (2 * (pieriCuts a).length) = pieriTarget a
    have hi : 2 * (pieriCuts a).length = 3 * (2 * m) := by rw [pieriCuts_length]; omega
    exact (congrArg (fun k : ℕ => monkPathVertex (pieriInitial a)
      (pieriForwardEdges a order) k) hi).trans (pieriForward_endpoint a order)
  · intro j
    change ColumnPieriStep ((pieriCuts a).get j)
      (monkPathVertex (pieriInitial a) (pieriForwardEdges a order) (2 * j.val))
      (monkPathVertex (pieriInitial a) (pieriForwardEdges a order) (2 * (j.val + 1)))
    by_cases hj : j.val < m
    · let site : Fin m := ⟨j.val, hj⟩
      have hget : (pieriCuts a).get j = pieriCut a (.inl site) := by
        have hidx : j = (⟨site.val, by rw [pieriCuts_length]; have := site.isLt; omega⟩ :
            Fin (pieriCuts a).length) := Fin.ext rfl
        exact (congrArg (pieriCuts a).get hidx).trans (pieriCuts_get_site a site)
      rw [hget]
      simpa only [site, Nat.mul_add, Nat.mul_one] using
        pieriAllocation_site_step a assignment site
    · let r : Fin (2 * m) := ⟨j.val - m, by
        have hlen := pieriCuts_length a; have := j.isLt; omega⟩
      have hget : (pieriCuts a).get j = pieriCut a (.inr r) := by
        have hidx : j = (⟨m + r.val, by rw [pieriCuts_length]; have := r.isLt; omega⟩ :
            Fin (pieriCuts a).length) := by apply Fin.ext; dsimp only [r]; omega
        exact (congrArg (pieriCuts a).get hidx).trans (pieriCuts_get_tail a r)
      have hi : 2 * j.val = 2 * m + 2 * r.val := by dsimp only [r]; omega
      have hi' : 2 * (j.val + 1) = 2 * m + (2 * r.val + 2) := by dsimp only [r]; omega
      rw [hget, hi, hi']
      exact pieriForward_last_columnStep a order r

/-- Read any endpoint of the allocation sequence as an even forward vertex. -/
@[simp] private theorem pieriAllocationSequence_apply {m : ℕ} (a : AllocationIntervals m)
    (assignment : a.Allocation) (j : Fin ((pieriCuts a).length + 1)) :
    (pieriAllocationSequence a assignment).val j =
      monkPathVertex (pieriInitial a) (pieriForwardEdges a (pieriAllocationOrder a assignment))
        (2 * j.val) := rfl

end Sandwich
