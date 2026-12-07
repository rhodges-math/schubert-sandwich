import SchubertSandwich.Paper.PieriAllocationPrefixes
import SchubertSandwich.Paper.PieriAllocationSequence

/-! # Recovering site owners from even endpoints

The A value of a job changes exactly when its site has been completed.
Consequently equal even endpoint sequences give equal site owners, and the
allocation-to-sequence map is injective.
-/

noncomputable section

namespace Sandwich

open Permanents SchubertIntersections Schubert.FinPermutation

private theorem owner_not_lt {m : ℕ} (a : AllocationIntervals m)
    (first second : Equiv.Perm (Fin (2 * m)))
    (heven : ∀ j : Fin ((pieriCuts a).length + 1),
      monkPathVertex (pieriInitial a) (pieriForwardEdges a first) (2 * j.val) =
        monkPathVertex (pieriInitial a) (pieriForwardEdges a second) (2 * j.val))
    (job : Fin (2 * m)) :
    ¬((twoPlaceEquiv m (first.symm job)).1.val <
      (twoPlaceEquiv m (second.symm job)).1.val) := by
  intro hlt
  let site := (twoPlaceEquiv m (first.symm job)).1
  let other := (twoPlaceEquiv m (second.symm job)).1
  let k := site.val + 1
  have hk : k ≤ m := by have := site.isLt; dsimp only [k]; omega
  let j : Fin ((pieriCuts a).length + 1) := ⟨k, by
    have hlen := pieriCuts_length a; omega⟩
  have hfirstDiv : (first.symm job).val / 2 = site.val :=
    (AllocationIntervals.column_site (first.symm job)).symm
  have hsecondDiv : (second.symm job).val / 2 = other.val :=
    (AllocationIntervals.column_site (second.symm job)).symm
  have hfirstUsed : (first.symm job).val < 2 * k := by dsimp only [k]; omega
  have hsecondUnused : ¬(second.symm job).val < 2 * k := by
    change site.val < other.val at hlt
    dsimp only [k]
    omega
  have hfirst := pieriJobPhase_endpoint a first job false (2 * k) (by omega)
  have hsecond := pieriJobPhase_endpoint a second job false (2 * k) (by omega)
  simp only [hfirstUsed, ite_true, transpositionEndpoint, pieriJobEdges] at hfirst
  simp only [hsecondUnused, ite_false, transpositionEndpoint, pieriJobEdges] at hsecond
  have hv := heven j
  rw [pieriForward_first_vertex a first _ (by dsimp only [j]; omega),
    pieriForward_first_vertex a second _ (by dsimp only [j]; omega)] at hv
  have hpoint := congrArg (fun P => P (pieriOpening a job)) hv
  have hbad := (pieriInitial a).injective (hfirst.symm.trans (hpoint.trans hsecond))
  exact (pieriOpening_lt_closing a job).ne hbad.symm

/-- Equal even forward endpoints determine the same allocated site for every job. -/
theorem pieriForward_owner_eq {m : ℕ} (a : AllocationIntervals m)
    (first second : Equiv.Perm (Fin (2 * m)))
    (heven : ∀ j : Fin ((pieriCuts a).length + 1),
      monkPathVertex (pieriInitial a) (pieriForwardEdges a first) (2 * j.val) =
        monkPathVertex (pieriInitial a) (pieriForwardEdges a second) (2 * j.val)) :
    ∀ job, (twoPlaceEquiv m (first.symm job)).1 = (twoPlaceEquiv m (second.symm job)).1 := by
  intro job
  apply Fin.ext
  exact Nat.le_antisymm (Nat.le_of_not_gt (owner_not_lt a second first
    (fun j => (heven j).symm) job)) (Nat.le_of_not_gt (owner_not_lt a first second heven job))

/-- Different allocations give different column endpoint sequences. -/
theorem pieriAllocationSequence_injective {m : ℕ} (a : AllocationIntervals m) :
    Function.Injective (pieriAllocationSequence a) := by
  intro first second heq
  have heven (j : Fin ((pieriCuts a).length + 1)) :
      monkPathVertex (pieriInitial a) (pieriForwardEdges a (pieriAllocationOrder a first))
          (2 * j.val) =
        monkPathVertex (pieriInitial a) (pieriForwardEdges a (pieriAllocationOrder a second))
          (2 * j.val) := congrArg (fun sequence => sequence.val j) heq
  have howner := pieriForward_owner_eq a _ _ heven
  apply Subtype.ext
  funext job
  exact (pieriAllocationOrder_owner a first job).symm.trans
    ((howner job).trans (pieriAllocationOrder_owner a second job))

end Sandwich
