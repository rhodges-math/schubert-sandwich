import SchubertSandwich.Paper.PieriForwardLastValues

/-! # Endpoint of the descending G,B word

Each G receives the preceding head value and each B receives its own G value.
The head finishes at zero; openings and dummy positions retain their values.
These values identify the endpoint with the prescribed cycle target.
-/

noncomputable section

namespace Sandwich

open Permanents SchubertIntersections

/-- The completed tail places 3j+3 at the G position of job j. -/
theorem pieriLast_intermediate_val {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (job : Fin (2 * m)) :
    (monkPathVertex (monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m))
      (pieriLastEdges a) (2 * (2 * m)) (pieriIntermediate a job)).val =
        3 * job.val + 3 := by
  let P := monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m)
  let r := job.rev
  let i : Fin (2 * (2 * m)) := ⟨2 * r.val, by have := r.isLt; omega⟩
  have h := monkPathVertex_star_after P (fun j => (pieriLastEdges a j).1)
    (pieriFinal a) (pieriLastPoints_injective a) (pieriLastPoint_ne_final a) i
    (2 * (2 * m)) i.isLt le_rfl
  change monkPathVertex P (pieriLastEdges a) (2 * (2 * m)) (pieriLastEdges a i).1 =
    monkPathVertex P (pieriLastEdges a) (2 * r.val) (pieriFinal a) at h
  have hp : (pieriLastEdges a i).1 = pieriIntermediate a job := by
    dsimp only [i]
    rw [pieriLastEdges_even]
    simp only [r, Fin.rev_rev]
  rw [hp] at h
  have hv := (congrArg Fin.val h).trans (pieriLast_even_head a order r.val r.isLt.le)
  have harith : 2 * m - r.val = job.val + 1 := by
    change 2 * m - job.rev.val = job.val + 1
    rw [Fin.val_rev]
    have := job.isLt
    omega
  exact hv.trans (by rw [harith]; omega)

/-- The completed tail places 3j+1 at the B position of job j. -/
theorem pieriLast_closing_val {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (job : Fin (2 * m)) :
    (monkPathVertex (monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m))
      (pieriLastEdges a) (2 * (2 * m)) (pieriClosing a job)).val = 3 * job.val + 1 := by
  let P := monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m)
  let r := job.rev
  let i : Fin (2 * (2 * m)) := ⟨2 * r.val + 1, by have := r.isLt; omega⟩
  have h := monkPathVertex_star_after P (fun j => (pieriLastEdges a j).1)
    (pieriFinal a) (pieriLastPoints_injective a) (pieriLastPoint_ne_final a) i
    (2 * (2 * m)) i.isLt le_rfl
  change monkPathVertex P (pieriLastEdges a) (2 * (2 * m)) (pieriLastEdges a i).1 =
    monkPathVertex P (pieriLastEdges a) (2 * r.val + 1) (pieriFinal a) at h
  have hp : (pieriLastEdges a i).1 = pieriClosing a job := by
    dsimp only [i]
    rw [pieriLastEdges_odd]
    simp only [r, Fin.rev_rev]
  rw [hp] at h
  simpa only [r, Fin.rev_rev] using
    (congrArg Fin.val h).trans (pieriLast_odd_head a order r)

/-- Dummy events are untouched by the whole prescribed tail. -/
theorem pieriLast_dummy {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m)))
    (event : (Fin m × Fin 3) ⊕ (Fin (2 * m) × Fin 3)) :
    monkPathVertex (monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m))
      (pieriLastEdges a) (2 * (2 * m)) (pieriNumbering a (.inr (.inr event))) =
        pieriInitial a (pieriNumbering a (.inr (.inr event))) := by
  let P := monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m)
  have heq : monkPathVertex P (pieriLastEdges a) (2 * (2 * m))
      (pieriNumbering a (.inr (.inr event))) = P (pieriNumbering a (.inr (.inr event))) := by
    apply monkPathVertex_apply_untouched _ _ _ _ le_rfl
    intro i _ b h
    cases b
    · by_cases hi : i.val % 2 = 0
      · simp only [transpositionEndpoint, pieriLastEdges, hi, ite_true] at h
        exact Sum.inr_ne_inl ((pieriNumbering a).injective h)
      · simp only [transpositionEndpoint, pieriLastEdges, hi, ite_false] at h
        exact Sum.inr_ne_inl ((pieriNumbering a).injective h)
    · change pieriNumbering a (.inr (.inr event)) =
        pieriNumbering a (.inr (.inl 0)) at h
      exact Sum.inr_ne_inl (Sum.inr.inj ((pieriNumbering a).injective h))
  exact heq.trans (pieriJobPhase_other a order (.inr event) (2 * m) le_rfl)

/-- The arbitrary-order job phase followed by the prescribed tail ends at the target. -/
theorem pieriLast_endpoint {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) :
    monkPathVertex (monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m))
      (pieriLastEdges a) (2 * (2 * m)) = pieriTarget a := by
  apply Equiv.ext
  intro p
  obtain ⟨event, rfl⟩ := (pieriNumbering a).surjective p
  rcases event with ⟨job, tag⟩ | event
  · fin_cases tag
    · apply Fin.ext
      exact (pieriLast_opening_val a order job _ le_rfl).trans
        (pieriTarget_opening a job).symm
    · apply Fin.ext
      exact (pieriLast_intermediate_val a order job).trans
        (pieriTarget_intermediate a job).symm
    · apply Fin.ext
      exact (pieriLast_closing_val a order job).trans (pieriTarget_closing a job).symm
  · rcases event with head | event
    · have hh : head = 0 := Subsingleton.elim _ _
      subst head
      apply Fin.ext
      change (monkPathVertex
        (monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m))
        (pieriLastEdges a) (2 * (2 * m)) (pieriFinal a)).val =
          (pieriTarget a (pieriFinal a)).val
      rw [pieriLast_even_head a order (2 * m) le_rfl, pieriTarget_final]
      simp only [Nat.sub_self, Nat.mul_zero]
    · exact (pieriLast_dummy a order event).trans
        ((pieriInitial_at_event a (.inr (.inr event))).trans (pieriTarget_dummy a event).symm)

end Sandwich
