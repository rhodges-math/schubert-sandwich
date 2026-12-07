import SchubertSandwich.Permanents.AllocationSlots

/-! # Allocations as unordered blocks of jobs

The fibres of an assignment form disjoint blocks covering every labelled job. Recording these
blocks instead of a head map preserves allocations and exposes the unordered pairs at Pieri sites.
-/

noncomputable section

namespace Permanents

open scoped Classical

variable {J S : Type*} [Fintype J]

/-- Capacity-sized allowed job blocks in which every labelled job occurs exactly once. -/
abbrev AllocationBlocks (allowed : J → S → Prop) (capacity : S → ℕ) :=
  {blocks : S → Finset J // (∀ site, (blocks site).card = capacity site) ∧
    (∀ site job, job ∈ blocks site → allowed job site) ∧
      ∀ job, ∃! site, job ∈ blocks site}

private def allocationOwner {allowed : J → S → Prop} {capacity : S → ℕ}
    (blocks : AllocationBlocks allowed capacity) (job : J) : S :=
  Classical.choose (blocks.property.2.2 job).exists

omit [Fintype J] in
private theorem allocationOwner_mem {allowed : J → S → Prop} {capacity : S → ℕ}
    (blocks : AllocationBlocks allowed capacity) (job : J) :
    job ∈ blocks.val (allocationOwner blocks job) :=
  Classical.choose_spec (blocks.property.2.2 job).exists

omit [Fintype J] in
private theorem allocationOwner_iff {allowed : J → S → Prop} {capacity : S → ℕ}
    (blocks : AllocationBlocks allowed capacity) (job : J) (site : S) :
    allocationOwner blocks job = site ↔ job ∈ blocks.val site := by
  constructor
  · rintro rfl
    exact allocationOwner_mem blocks job
  · intro h
    exact ExistsUnique.unique (blocks.property.2.2 job) (allocationOwner_mem blocks job) h

private def allocationFibres {allowed : J → S → Prop} {capacity : S → ℕ}
    (assignment : CapacityAllocation allowed capacity) : AllocationBlocks allowed capacity :=
  ⟨fun site => Finset.univ.filter (fun job => assignment.val job = site), ⟨by
      intro site
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using assignment.property.2 site,
    by
      intro site job hjob
      have hsite := (Finset.mem_filter.mp hjob).2
      rw [← hsite]
      exact assignment.property.1 job,
    by
      intro job
      refine ⟨assignment.val job, by simp, ?_⟩
      intro site hsite
      exact ((Finset.mem_filter.mp hsite).2).symm⟩⟩

/-- Taking all site fibres and assigning each job to its unique block are inverse operations. -/
def allocationBlocksEquiv (allowed : J → S → Prop) (capacity : S → ℕ) :
    CapacityAllocation allowed capacity ≃ AllocationBlocks allowed capacity where
  toFun := allocationFibres
  invFun blocks := ⟨allocationOwner blocks, ⟨by
      intro job
      exact blocks.property.2.1 _ _ (allocationOwner_mem blocks job),
    by
      intro site
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hfilter : (Finset.univ.filter fun job => allocationOwner blocks job = site) =
          blocks.val site := by
        ext job
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, allocationOwner_iff]
      rw [hfilter]
      exact blocks.property.1 site⟩⟩
  left_inv assignment := by
    apply Subtype.ext
    funext job
    have h := allocationOwner_mem (allocationFibres assignment) job
    exact ((Finset.mem_filter.mp h).2).symm
  right_inv blocks := by
    apply Subtype.ext
    funext site
    ext job
    exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ job))).trans
      (allocationOwner_iff blocks job site)

end Permanents
