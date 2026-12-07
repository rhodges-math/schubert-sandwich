import SchubertSandwich.Permanents.AllocationSlots

/-! # Raising capacities by singleton jobs

An extra job forced to a particular site raises that site's capacity by one. Removing all such
jobs recovers the original allocation, so raising capacity-one sites to two preserves the count.
-/

noncomputable section

namespace Permanents

open scoped Classical

variable {J S : Type*} [Fintype J] [Fintype S]

/-- Original jobs keep their allowed sites, and each added job is forced to its own site. -/
def forcedJobAllowed (allowed : J → S → Prop) (forced : S → Prop) :
    J ⊕ {site // forced site} → S → Prop :=
  Sum.elim allowed (fun job site => site = job.val)

private theorem forcedJob_fiber (forced : S → Prop) (site : S) :
    Nat.card {job : {site // forced site} // job.val = site} = if forced site then 1 else 0 := by
  by_cases h : forced site
  · simp only [h, ↓reduceIte]
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨⟨site, h⟩, rfl⟩, ?_⟩
    rintro ⟨⟨other, hother⟩, heq⟩
    change other = site at heq
    subst other
    rfl
  · simp only [h, ↓reduceIte]
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
    exact ⟨fun job => h (job.property ▸ job.val.property)⟩

private theorem forcedAssignment_fiber (a : J → S) (forced : S → Prop) (site : S) :
    Nat.card {job : J ⊕ {site // forced site} // Sum.elim a Subtype.val job = site} =
      Nat.card {job // a job = site} + if forced site then 1 else 0 := by
  rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  congr 1
  exact forcedJob_fiber forced site

/-- Adding the singleton jobs is a reversible capacity-raising operation on allocations. -/
def forcedJobAllocationEquiv (allowed : J → S → Prop) (capacity : S → ℕ)
    (forced : S → Prop) :
    CapacityAllocation allowed capacity ≃
      CapacityAllocation (forcedJobAllowed allowed forced)
        (fun site => capacity site + if forced site then 1 else 0) where
  toFun a := ⟨Sum.elim a.val Subtype.val, ⟨by
      intro job
      cases job with
      | inl job => exact a.property.1 job
      | inr job => rfl,
    fun site => (forcedAssignment_fiber a.val forced site).trans
      (congrArg (fun n => n + if forced site then 1 else 0) (a.property.2 site))⟩⟩
  invFun a := ⟨fun job => a.val (.inl job), ⟨fun job => a.property.1 (.inl job), by
    intro site
    have hmap : a.val = Sum.elim (fun job => a.val (.inl job)) Subtype.val := by
      funext job
      cases job with
      | inl job => rfl
      | inr job => exact a.property.1 (.inr job)
    have h := a.property.2 site
    rw [hmap, forcedAssignment_fiber] at h
    exact Nat.add_right_cancel h⟩⟩
  left_inv a := by apply Subtype.ext; rfl
  right_inv a := by
    apply Subtype.ext
    funext job
    cases job with
    | inl job => rfl
    | inr job => exact (a.property.1 (.inr job)).symm

/-- Singleton jobs preserve the allocation count when the target capacities are raised with them. -/
theorem card_forcedJobAllocations (allowed : J → S → Prop) (capacity : S → ℕ)
    (forced : S → Prop) :
    Nat.card (CapacityAllocation (forcedJobAllowed allowed forced)
      (fun site => capacity site + if forced site then 1 else 0)) =
      Nat.card (CapacityAllocation allowed capacity) :=
  (Nat.card_congr (forcedJobAllocationEquiv allowed capacity forced)).symm

omit [Fintype J] [Fintype S] in
/-- Adding a singleton precisely at the capacity-one sites makes every capacity two. -/
theorem raise_one_two_capacities (capacity : S → ℕ)
    (hcapacity : ∀ site, capacity site = 1 ∨ capacity site = 2) :
    (fun site => capacity site + if capacity site = 1 then 1 else 0) = fun _ => 2 := by
  funext site
  rcases hcapacity site with h | h <;> simp only [h, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd]

end Permanents
