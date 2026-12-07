import SchubertSandwich.Paper.PieriAllocationOrder

/-! # Job prefixes depend only on the completed job set

A job endpoint changes exactly when that job has occurred. Thus the endpoint
after the first pairs of sites depends only on their allocated jobs, and not
on the order chosen inside a site's pair.
-/

noncomputable section

namespace Sandwich

open Permanents SchubertIntersections Schubert.FinPermutation

/-- A job endpoint changes to its partner's initial value precisely after that job is used. -/
theorem pieriJobPhase_endpoint {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (job : Fin (2 * m)) (b : Bool)
    (k : ℕ) (hk : k ≤ 2 * m) :
    monkPathVertex (pieriInitial a) (pieriJobEdges a order) k
      (transpositionEndpoint (pieriJobEdges a 1) (job, b)) =
      if (order.symm job).val < k then
        pieriInitial a (transpositionEndpoint (pieriJobEdges a 1) (job, !b))
      else pieriInitial a (transpositionEndpoint (pieriJobEdges a 1) (job, b)) := by
  by_cases hi : (order.symm job).val < k
  · simp only [hi, ite_true]
    have h := monkPathVertex_apply_used (pieriInitial a) (pieriJobEdges a order)
      (pieriJobEndpoints_injective a order) (order.symm job) b k hi hk
    simpa only [transpositionEndpoint, pieriJobEdges, Equiv.apply_symm_apply,
      Equiv.Perm.one_apply] using h
  · simp only [hi, ite_false]
    have h := monkPathVertex_apply_untouched (pieriInitial a) (pieriJobEdges a order)
      (transpositionEndpoint (pieriJobEdges a order) (order.symm job, b)) k hk (by
        intro i hik c heq
        have hp : (order.symm job, b) = (i, c) := pieriJobEndpoints_injective a order heq
        have hv := congrArg (fun p : Fin (2 * m) × Bool => p.1.val) hp
        change (order.symm job).val = i.val at hv
        omega)
    simpa only [transpositionEndpoint, pieriJobEdges, Equiv.apply_symm_apply,
      Equiv.Perm.one_apply] using h

/-- Equal completed job sets give equal job-phase vertices. -/
theorem pieriJobPrefix_eq {m : ℕ} (a : AllocationIntervals m)
    (first second : Equiv.Perm (Fin (2 * m))) (k : ℕ) (hk : k ≤ 2 * m)
    (hselected : ∀ job, (first.symm job).val < k ↔ (second.symm job).val < k) :
    monkPathVertex (pieriInitial a) (pieriJobEdges a first) k =
      monkPathVertex (pieriInitial a) (pieriJobEdges a second) k := by
  apply Equiv.ext
  intro p
  obtain ⟨event, rfl⟩ := (pieriNumbering a).surjective p
  rcases event with ⟨job, tag⟩ | event
  · fin_cases tag
    · change monkPathVertex (pieriInitial a) (pieriJobEdges a first) k (pieriOpening a job) =
        monkPathVertex (pieriInitial a) (pieriJobEdges a second) k (pieriOpening a job)
      have hfirst := pieriJobPhase_endpoint a first job false k hk
      have hsecond := pieriJobPhase_endpoint a second job false k hk
      simp only [hselected job] at hfirst
      simpa [transpositionEndpoint, pieriJobEdges] using hfirst.trans hsecond.symm
    · exact (pieriJobPhase_intermediate a first job k hk).trans
        (pieriJobPhase_intermediate a second job k hk).symm
    · change monkPathVertex (pieriInitial a) (pieriJobEdges a first) k (pieriClosing a job) =
        monkPathVertex (pieriInitial a) (pieriJobEdges a second) k (pieriClosing a job)
      have hfirst := pieriJobPhase_endpoint a first job true k hk
      have hsecond := pieriJobPhase_endpoint a second job true k hk
      simp only [hselected job] at hfirst
      simpa [transpositionEndpoint, pieriJobEdges] using hfirst.trans hsecond.symm
  · exact (pieriJobPhase_other a first event k hk).trans
      (pieriJobPhase_other a second event k hk).symm

/-- Pair-site owners determine every even vertex of the complete forward word. -/
theorem pieriForward_even_eq {m : ℕ} (a : AllocationIntervals m)
    (first second : Equiv.Perm (Fin (2 * m)))
    (howner : ∀ job, (twoPlaceEquiv m (first.symm job)).1 =
      (twoPlaceEquiv m (second.symm job)).1)
    (j : Fin ((pieriCuts a).length + 1)) :
    monkPathVertex (pieriInitial a) (pieriForwardEdges a first) (2 * j.val) =
      monkPathVertex (pieriInitial a) (pieriForwardEdges a second) (2 * j.val) := by
  by_cases hj : j.val ≤ m
  · rw [pieriForward_first_vertex a first _ (by omega),
      pieriForward_first_vertex a second _ (by omega)]
    apply pieriJobPrefix_eq a first second _ (by omega)
    intro job
    have hv := congrArg Fin.val (howner job)
    rw [AllocationIntervals.column_site, AllocationIntervals.column_site] at hv
    omega
  · let k := 2 * j.val - 2 * m
    have hk : k ≤ 2 * (2 * m) := by
      have hlen := pieriCuts_length a
      have := j.isLt
      dsimp only [k]
      omega
    have hi : 2 * j.val = 2 * m + k := by dsimp only [k]; omega
    have hfirst := pieriForward_last_vertex a first k hk
    have hsecond := pieriForward_last_vertex a second k hk
    have hindex := congrArg (fun t : ℕ =>
      monkPathVertex (pieriInitial a) (pieriForwardEdges a first) t) hi
    have hindex' := congrArg (fun t : ℕ =>
      monkPathVertex (pieriInitial a) (pieriForwardEdges a second) t) hi
    have hbase : monkPathVertex (pieriInitial a) (pieriJobEdges a first) (2 * m) =
        monkPathVertex (pieriInitial a) (pieriJobEdges a second) (2 * m) := by
      exact (monkPathVertex_product (pieriInitial a) (pieriJobEdges a first)).trans
        ((congrArg (fun P => pieriInitial a * P)
          ((pieriJobProduct_order a first).trans (pieriJobProduct_order a second).symm)).trans
          (monkPathVertex_product (pieriInitial a) (pieriJobEdges a second)).symm)
    rw [hbase] at hfirst
    exact (hindex.trans hfirst).trans (hindex'.trans hsecond).symm

/-- The owner encoded by the fixed job order is the original allocation. -/
theorem pieriAllocationOrder_owner {m : ℕ} (a : AllocationIntervals m)
    (assignment : a.Allocation) (job : Fin (2 * m)) :
    (twoPlaceEquiv m ((pieriAllocationOrder a assignment).symm job)).1 =
      assignment.val job := by
  have h := pieriAllocationOrder_site a assignment ((pieriAllocationOrder a assignment).symm job)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

end Sandwich
