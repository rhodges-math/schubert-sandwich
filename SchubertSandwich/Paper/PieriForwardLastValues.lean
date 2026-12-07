import SchubertSandwich.Paper.PieriForwardLastPositions
import SchubertSandwich.Paper.PieriForwardJobValues

/-! # Values before the descending G,B pairs

Before pair r the head carries 3(d-r). Before its G swap that G value is 3j+1;
before its B swap the head carries 3j+1 and B still carries 3j. Every A value
stays 3j+2 throughout the final word.
-/

noncomputable section

namespace Sandwich

open Permanents SchubertIntersections

/-- Before pair r the head contains three times the number of jobs still unprocessed. -/
theorem pieriLast_even_head {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (r : ℕ) (hr : r ≤ 2 * m) :
    (monkPathVertex (monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m))
      (pieriLastEdges a) (2 * r) (pieriFinal a)).val = 3 * (2 * m - r) := by
  let P := monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m)
  by_cases hr0 : r = 0
  · subst r
    simpa only [Nat.mul_zero, monkPathVertex_zero, Nat.sub_zero] using
      pieriJobs_final_val a order
  · let i : Fin (2 * (2 * m)) := ⟨2 * r - 1, by omega⟩
    have hi : i.val + 1 = 2 * r := by dsimp only [i]; omega
    have hodd : ¬i.val % 2 = 0 := by dsimp only [i]; omega
    have hjob : (pieriLastJob i).val = 2 * m - r := by
      dsimp only [pieriLastJob, i]
      omega
    have h := monkPathVertex_star_head P (fun j => (pieriLastEdges a j).1)
      (pieriFinal a) (pieriLastPoints_injective a) (pieriLastPoint_ne_final a) i
    change monkPathVertex P (pieriLastEdges a) (i.val + 1) (pieriFinal a) =
      P (pieriLastEdges a i).1 at h
    rw [hi] at h
    have hpoint : (pieriLastEdges a i).1 = pieriClosing a (pieriLastJob i) := by
      simp only [pieriLastEdges, hodd, ite_false]
    rw [hpoint] at h
    have hv := (congrArg Fin.val h).trans (pieriJobs_closing_val a order (pieriLastJob i))
    rwa [hjob] at hv

/-- After the G swap of a pair, the head carries that job's original G value. -/
theorem pieriLast_odd_head {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (r : Fin (2 * m)) :
    (monkPathVertex (monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m))
      (pieriLastEdges a) (2 * r.val + 1) (pieriFinal a)).val = 3 * r.rev.val + 1 := by
  let P := monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m)
  let i : Fin (2 * (2 * m)) := ⟨2 * r.val, by have := r.isLt; omega⟩
  have h := monkPathVertex_star_head P (fun j => (pieriLastEdges a j).1)
    (pieriFinal a) (pieriLastPoints_injective a) (pieriLastPoint_ne_final a) i
  change monkPathVertex P (pieriLastEdges a) (2 * r.val + 1) (pieriFinal a) =
    P (pieriLastEdges a i).1 at h
  have hp : (pieriLastEdges a i).1 = pieriIntermediate a r.rev := by
    dsimp only [i]
    rw [pieriLastEdges_even]
  rw [hp] at h
  exact (congrArg Fin.val h).trans (pieriJobs_intermediate_val a order r.rev)

/-- A G position is untouched before its own tail step. -/
theorem pieriLast_even_G {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (r : Fin (2 * m)) :
    (monkPathVertex (monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m))
      (pieriLastEdges a) (2 * r.val) (pieriIntermediate a r.rev)).val = 3 * r.rev.val + 1 := by
  let P := monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m)
  let i : Fin (2 * (2 * m)) := ⟨2 * r.val, by have := r.isLt; omega⟩
  have h := monkPathVertex_star_before P (fun j => (pieriLastEdges a j).1)
    (pieriFinal a) (pieriLastPoints_injective a) (pieriLastPoint_ne_final a) i (2 * r.val) le_rfl
  change monkPathVertex P (pieriLastEdges a) (2 * r.val) (pieriLastEdges a i).1 =
    P (pieriLastEdges a i).1 at h
  have hp : (pieriLastEdges a i).1 = pieriIntermediate a r.rev := by
    dsimp only [i]
    rw [pieriLastEdges_even]
  simp only [hp] at h
  exact (congrArg Fin.val h).trans (pieriJobs_intermediate_val a order r.rev)

/-- A B position is untouched before the second tail step of its pair. -/
theorem pieriLast_odd_B {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (r : Fin (2 * m)) :
    (monkPathVertex (monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m))
      (pieriLastEdges a) (2 * r.val + 1) (pieriClosing a r.rev)).val = 3 * r.rev.val := by
  let P := monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m)
  let i : Fin (2 * (2 * m)) := ⟨2 * r.val + 1, by have := r.isLt; omega⟩
  have h := monkPathVertex_star_before P (fun j => (pieriLastEdges a j).1)
    (pieriFinal a) (pieriLastPoints_injective a) (pieriLastPoint_ne_final a) i
      (2 * r.val + 1) le_rfl
  change monkPathVertex P (pieriLastEdges a) (2 * r.val + 1) (pieriLastEdges a i).1 =
    P (pieriLastEdges a i).1 at h
  have hp : (pieriLastEdges a i).1 = pieriClosing a r.rev := by
    dsimp only [i]
    rw [pieriLastEdges_odd]
  simp only [hp] at h
  exact (congrArg Fin.val h).trans (pieriJobs_closing_val a order r.rev)

/-- All A positions keep their post-job value throughout the final star word. -/
theorem pieriLast_opening_val {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (job : Fin (2 * m)) (k : ℕ) (hk : k ≤ 2 * (2 * m)) :
    (monkPathVertex (monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m))
      (pieriLastEdges a) k (pieriOpening a job)).val = 3 * job.val + 2 := by
  let P := monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m)
  have heq : monkPathVertex P (pieriLastEdges a) k (pieriOpening a job) =
      P (pieriOpening a job) := by
    apply monkPathVertex_apply_untouched _ _ _ k hk
    intro i _ b h
    cases b
    · by_cases hi : i.val % 2 = 0
      · simp only [transpositionEndpoint, pieriLastEdges, hi, ite_true] at h
        change pieriNumbering a (.inl (job, 0)) =
          pieriNumbering a (.inl (pieriLastJob i, 1)) at h
        have ht := congrArg Prod.snd (Sum.inl.inj ((pieriNumbering a).injective h))
        norm_num at ht
      · simp only [transpositionEndpoint, pieriLastEdges, hi, ite_false] at h
        change pieriNumbering a (.inl (job, 0)) =
          pieriNumbering a (.inl (pieriLastJob i, 2)) at h
        have ht := congrArg Prod.snd (Sum.inl.inj ((pieriNumbering a).injective h))
        norm_num at ht
    · change pieriNumbering a (.inl (job, 0)) = pieriNumbering a (.inr (.inl 0)) at h
      exact Sum.inl_ne_inr ((pieriNumbering a).injective h)
  exact (congrArg Fin.val heq).trans (pieriJobs_opening_val a order job)

end Sandwich
