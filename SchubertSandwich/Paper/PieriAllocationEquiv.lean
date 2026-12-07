import SchubertSandwich.Paper.PieriAllocationInjective
import SchubertSandwich.Paper.PieriReverseRefinement

/-! # Allocations and column endpoint sequences

A job order with allowed consecutive site pairs gives an allocation by
forgetting the two slot labels. Reverse rigidity gives such an order for every
column endpoint sequence. Endpoints depend only on site owners, so the fixed
allocation construction is bijective.
-/

noncomputable section

namespace Sandwich

open Permanents SchubertIntersections Schubert.FinPermutation

private def orderSlots {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m)))
    (hallowed : ∀ i, a.allowed (order i) (twoPlaceEquiv m i).1) :
    SlotMatching a.allowed (fun _ => 2) :=
  ⟨order.symm.trans (twoPlaceEquiv m), fun job => by
    change a.allowed job (twoPlaceEquiv m (order.symm job)).1
    have h := hallowed (order.symm job)
    simpa only [Equiv.apply_symm_apply] using h⟩

/-- Forget slot order in an allowed consecutive-pair job ordering. -/
def pieriOrderAllocation {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m)))
    (hallowed : ∀ i, a.allowed (order i) (twoPlaceEquiv m i).1) : a.Allocation :=
  (slotMatchingEquiv a.allowed (fun _ => 2) (orderSlots a order hallowed)).1

/-- The allocation obtained from an order records the first component of its inverse slot. -/
@[simp] theorem pieriOrderAllocation_apply {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m)))
    (hallowed : ∀ i, a.allowed (order i) (twoPlaceEquiv m i).1) (job : Fin (2 * m)) :
    (pieriOrderAllocation a order hallowed).val job =
      (twoPlaceEquiv m (order.symm job)).1 := rfl

/-- Every column endpoint sequence comes from an allowed capacity-two allocation. -/
theorem pieriAllocationSequence_surjective {m : ℕ} (a : AllocationIntervals m) (hm : 0 < m) :
    Function.Surjective (pieriAllocationSequence a) := by
  intro sequence
  obtain ⟨order, he, heven⟩ := pieriSequence_order a hm sequence
  have hallowed (i : Fin (2 * m)) : a.allowed (order i) (twoPlaceEquiv m i).1 := by
    have h := pieriSequence_order_allowed a sequence order he i
    have hsite : (⟨i.val / 2, by have := i.isLt; omega⟩ : Fin m) =
        (twoPlaceEquiv m i).1 := Fin.ext (AllocationIntervals.column_site i).symm
    rwa [hsite] at h
  let assignment := pieriOrderAllocation a order hallowed
  refine ⟨assignment, ?_⟩
  apply Subtype.ext
  funext j
  have howner (job : Fin (2 * m)) : (twoPlaceEquiv m (order.symm job)).1 =
      (twoPlaceEquiv m ((pieriAllocationOrder a assignment).symm job)).1 := by
    exact (pieriOrderAllocation_apply a order hallowed job).symm.trans
      (pieriAllocationOrder_owner a assignment job).symm
  exact (pieriForward_even_eq a order (pieriAllocationOrder a assignment) howner j).symm.trans
    (heven j).symm

/-- Allocations are in bijection with the two-box column endpoint sequences of the construction. -/
def pieriAllocationEquiv {m : ℕ} (a : AllocationIntervals m) (hm : 0 < m) :
    a.Allocation ≃
      ColumnPieriSequence (pieriCuts a) (pieriInitial a) (pieriTarget a) :=
  Equiv.ofBijective (pieriAllocationSequence a)
    ⟨pieriAllocationSequence_injective a, pieriAllocationSequence_surjective a hm⟩

/-- Each allocation is counted exactly once by the column endpoint sequence family. -/
theorem pieriSequence_card_eq_allocations {m : ℕ} (a : AllocationIntervals m) (hm : 0 < m) :
    Nat.card (ColumnPieriSequence (pieriCuts a) (pieriInitial a) (pieriTarget a)) = a.count :=
  (Nat.card_congr (pieriAllocationEquiv a hm)).symm

end Sandwich
