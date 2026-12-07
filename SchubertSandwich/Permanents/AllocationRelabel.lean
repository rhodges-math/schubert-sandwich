import SchubertSandwich.Permanents.AllocationSlots

/-! # Relabelling the jobs of a capacity allocation

A bijection of job labels preserves every site fibre and its cardinality. Thus it gives a
bijection of allocations when allowed-site predicates are pulled back by the same label map.
-/

noncomputable section

namespace Permanents

open scoped Classical

/-- Renumber jobs without changing their allowed sites or the capacities they fill. -/
def capacityAllocationJobEquiv {J K S : Type*}
    (numbering : J ≃ K) (allowed : J → S → Prop) (capacity : S → ℕ) :
    CapacityAllocation allowed capacity ≃
      CapacityAllocation (fun job => allowed (numbering.symm job)) capacity where
  toFun assignment := ⟨fun job => assignment.val (numbering.symm job),
    fun job => assignment.property.1 (numbering.symm job), fun site => by
      have e : {job : J // assignment.val job = site} ≃
          {job : K // assignment.val (numbering.symm job) = site} :=
        numbering.subtypeEquiv (fun job => by simp only [Equiv.symm_apply_apply])
      exact (Nat.card_congr e).symm.trans (assignment.property.2 site)⟩
  invFun assignment := ⟨fun job => assignment.val (numbering job),
    fun job => by simpa only [Equiv.symm_apply_apply] using assignment.property.1 (numbering job),
    fun site => by
      have e : {job : J // assignment.val (numbering job) = site} ≃
          {job : K // assignment.val job = site} :=
        numbering.subtypeEquiv (fun _ => Iff.rfl)
      exact (Nat.card_congr e).trans (assignment.property.2 site)⟩
  left_inv assignment := by
    apply Subtype.ext
    funext job
    exact congrArg assignment.val (numbering.symm_apply_apply job)
  right_inv assignment := by
    apply Subtype.ext
    funext job
    exact congrArg assignment.val (numbering.apply_symm_apply job)

end Permanents
