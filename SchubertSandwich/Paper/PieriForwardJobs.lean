import SchubertSandwich.Paper.PieriForwardPositions
import Mathlib.Tactic.FinCases

/-! # Values during the disjoint job phase

The current job's two endpoints and every G mark are untouched by preceding jobs.
At the end each A,B pair is exchanged and all other events are fixed. These
pointwise descriptions show that the complete first product is independent of order.
-/

noncomputable section

namespace Sandwich

open Permanents SchubertIntersections

/-- Both endpoints of the next job retain their initial values before its step. -/
theorem pieriJobPhase_next {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (i : Fin (2 * m)) (b : Bool) :
    monkPathVertex (pieriInitial a) (pieriJobEdges a order) i.val
      (transpositionEndpoint (pieriJobEdges a order) (i, b)) =
      pieriInitial a (transpositionEndpoint (pieriJobEdges a order) (i, b)) := by
  apply monkPathVertex_apply_untouched _ _ _ i.val i.isLt.le
  intro j hji c heq
  have hp : (i, b) = (j, c) := pieriJobEndpoints_injective a order heq
  have hv : i.val = j.val :=
    congrArg (fun p : Fin (2 * m) × Bool => p.1.val) hp
  omega

/-- An event outside the A,B marks is untouched by every prefix of the job phase. -/
theorem pieriJobPhase_untouched {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (event : PieriEvent m)
    (h : ∀ job : Fin (2 * m), event ≠ .inl (job, 0) ∧ event ≠ .inl (job, 2))
    (k : ℕ) (hk : k ≤ 2 * m) :
    monkPathVertex (pieriInitial a) (pieriJobEdges a order) k (pieriNumbering a event) =
      pieriInitial a (pieriNumbering a event) := by
  apply monkPathVertex_apply_untouched _ _ _ k hk
  intro i _ b heq
  cases b
  · apply (h (order i)).1
    apply (pieriNumbering a).injective
    simpa [transpositionEndpoint, pieriJobEdges, pieriOpening] using heq
  · apply (h (order i)).2
    apply (pieriNumbering a).injective
    simpa [transpositionEndpoint, pieriJobEdges, pieriClosing] using heq

/-- Every G mark retains its initial value throughout the job phase. -/
theorem pieriJobPhase_intermediate {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (job : Fin (2 * m)) (k : ℕ) (hk : k ≤ 2 * m) :
    monkPathVertex (pieriInitial a) (pieriJobEdges a order) k (pieriIntermediate a job) =
      pieriInitial a (pieriIntermediate a job) := by
  apply pieriJobPhase_untouched a order (.inl (job, 1)) _ k hk
  intro other
  constructor <;> intro heq
  all_goals
    have ht := congrArg Prod.snd (Sum.inl.inj heq)
    norm_num at ht

/-- Every non-job event retains its initial value throughout the job phase. -/
theorem pieriJobPhase_other {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m)))
    (event : Fin 1 ⊕ ((Fin m × Fin 3) ⊕ (Fin (2 * m) × Fin 3)))
    (k : ℕ) (hk : k ≤ 2 * m) :
    monkPathVertex (pieriInitial a) (pieriJobEdges a order) k
      (pieriNumbering a (.inr event)) = pieriInitial a (pieriNumbering a (.inr event)) := by
  apply pieriJobPhase_untouched a order (.inr event) _ k hk
  intro job
  exact ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩

/-- At the end of the first phase each opening contains its job's original closing value. -/
theorem pieriJobPhase_opening {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (job : Fin (2 * m)) :
    monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m) (pieriOpening a job) =
      pieriInitial a (pieriClosing a job) := by
  have h := monkPathVertex_apply_used (pieriInitial a) (pieriJobEdges a order)
    (pieriJobEndpoints_injective a order) (order.symm job) false (2 * m)
    (order.symm job).isLt le_rfl
  simpa [transpositionEndpoint, pieriJobEdges] using h

/-- At the end of the first phase each closing contains its job's original opening value. -/
theorem pieriJobPhase_closing {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (job : Fin (2 * m)) :
    monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m) (pieriClosing a job) =
      pieriInitial a (pieriOpening a job) := by
  have h := monkPathVertex_apply_used (pieriInitial a) (pieriJobEdges a order)
    (pieriJobEndpoints_injective a order) (order.symm job) true (2 * m)
    (order.symm job).isLt le_rfl
  simpa [transpositionEndpoint, pieriJobEdges] using h

/-- The disjoint job transpositions have the same complete product in every job order. -/
theorem pieriJobProduct_order {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) :
    transpositionProduct (pieriJobEdges a order) = transpositionProduct (pieriJobEdges a 1) := by
  have hvertices : monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m) =
      monkPathVertex (pieriInitial a) (pieriJobEdges a 1) (2 * m) := by
    apply Equiv.ext
    intro p
    obtain ⟨event, rfl⟩ := (pieriNumbering a).surjective p
    cases event with
    | inl jt =>
      rcases jt with ⟨job, tag⟩
      fin_cases tag
      · change monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m)
          (pieriOpening a job) =
          monkPathVertex (pieriInitial a) (pieriJobEdges a 1) (2 * m) (pieriOpening a job)
        rw [pieriJobPhase_opening, pieriJobPhase_opening]
      · change monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m)
          (pieriIntermediate a job) =
          monkPathVertex (pieriInitial a) (pieriJobEdges a 1) (2 * m) (pieriIntermediate a job)
        rw [pieriJobPhase_intermediate a order job _ le_rfl,
          pieriJobPhase_intermediate a 1 job _ le_rfl]
      · change monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m)
          (pieriClosing a job) =
          monkPathVertex (pieriInitial a) (pieriJobEdges a 1) (2 * m) (pieriClosing a job)
        rw [pieriJobPhase_closing, pieriJobPhase_closing]
    | inr event =>
      rw [pieriJobPhase_other a order event _ le_rfl, pieriJobPhase_other a 1 event _ le_rfl]
  simp only [monkPathVertex_product] at hvertices
  exact mul_left_cancel hvertices

end Sandwich
