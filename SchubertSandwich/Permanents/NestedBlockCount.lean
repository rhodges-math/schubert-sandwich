import SchubertSandwich.Permanents.NestedBlockCountData
import SchubertSandwich.Permanents.AllocationBlocks

/-! # Complete allocations as nested block runs

Disjoint blocks whose capacities sum to the number of labelled jobs cover
every job. Thus choosing these blocks successively preserves complete
allocations. Reversing the site order makes deadline eligibility nested.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

universe u

variable {J : Type u} [Fintype J] [DecidableEq J]

/-- Capacity-sized disjoint blocks exhaust all jobs when their total size is the job count. -/
theorem nestedFamily_covers {K : ℕ} (allowed : ℕ → Finset J) (capacity : ℕ → ℕ)
    (hsum : ∑ i : Fin K, capacity i.val = Fintype.card J)
    (blocks : NestedBlockFamily allowed capacity ∅ 0 K) (job : J) :
    ∃! site, job ∈ blocks.val site := by
  have hunion : Finset.univ.biUnion blocks.val = Finset.univ := by
    apply (Finset.card_eq_iff_eq_univ _).mp
    rw [Finset.card_biUnion]
    · simpa only [(blocks.property.1 _).2, Nat.zero_add] using hsum
    · intro i _ j _ hij
      exact blocks.property.2 i j hij
  have hjob : job ∈ Finset.univ.biUnion blocks.val := by rw [hunion]; exact Finset.mem_univ _
  obtain ⟨site, _, hsite⟩ := Finset.mem_biUnion.mp hjob
  refine ⟨site, hsite, ?_⟩
  intro other hother
  by_contra hne
  exact Finset.disjoint_left.mp (blocks.property.2 other site hne) hother hsite

/-- Complete allocation blocks are equivalent to disjoint families with empty initial usage. -/
def allocationNestedFamilyEquiv {K : ℕ} (allowed : ℕ → Finset J) (capacity : ℕ → ℕ)
    (hsum : ∑ i : Fin K, capacity i.val = Fintype.card J) :
    AllocationBlocks (fun job (site : Fin K) => job ∈ allowed site.val)
        (fun site => capacity site.val) ≃
      NestedBlockFamily allowed capacity ∅ 0 K where
  toFun blocks := ⟨blocks.val, ⟨by
      intro site
      refine ⟨?_, by simpa only [Nat.zero_add] using blocks.property.1 site⟩
      intro job hj
      simpa only [Nat.zero_add, Finset.sdiff_empty] using blocks.property.2.1 site job hj,
    by
      intro i j hij
      apply Finset.disjoint_left.mpr
      intro job hi hj
      exact hij (ExistsUnique.unique (blocks.property.2.2 job) hi hj)⟩⟩
  invFun blocks := ⟨blocks.val, ⟨by
      intro site
      simpa only [Nat.zero_add] using (blocks.property.1 site).2,
    by
      intro site job hj
      simpa only [Nat.zero_add, Finset.sdiff_empty] using (blocks.property.1 site).1 hj,
    nestedFamily_covers allowed capacity hsum blocks⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reindexing sites preserves capacities, eligibility, and unique ownership of each job. -/
def allocationBlocksReindex {S T : Type*} (e : T ≃ S) (allowed : J → S → Prop)
    (capacity : S → ℕ) :
    AllocationBlocks allowed capacity ≃
      AllocationBlocks (fun job site => allowed job (e site)) (fun site => capacity (e site)) where
  toFun blocks := ⟨fun site => blocks.val (e site), ⟨fun site => blocks.property.1 _,
    fun site job h => blocks.property.2.1 _ _ h, by
      intro job
      obtain ⟨site, hsite, huniq⟩ := blocks.property.2.2 job
      refine ⟨e.symm site, by simpa only [e.apply_symm_apply] using hsite, ?_⟩
      intro other hother
      apply e.injective
      rw [e.apply_symm_apply]
      exact huniq _ hother⟩⟩
  invFun blocks := ⟨fun site => blocks.val (e.symm site), ⟨by
      intro site
      simpa only [e.apply_symm_apply] using blocks.property.1 (e.symm site),
    by
      intro site job h
      simpa only [e.apply_symm_apply] using blocks.property.2.1 _ _ h,
    by
      intro job
      obtain ⟨site, hsite, huniq⟩ := blocks.property.2.2 job
      refine ⟨e site, by simpa only [e.symm_apply_apply] using hsite, ?_⟩
      intro other hother
      apply e.symm.injective
      rw [e.symm_apply_apply]
      exact huniq _ hother⟩⟩
  left_inv blocks := by
    apply Subtype.ext
    funext site
    exact congrArg blocks.val (e.apply_symm_apply site)
  right_inv blocks := by
    apply Subtype.ext
    funext site
    exact congrArg blocks.val (e.symm_apply_apply site)

/-- The jobs eligible for a site in descending numerical order. -/
def descendingAllowed (K : ℕ) (deadline : J → ℕ) (step : ℕ) : Finset J :=
  Finset.univ.filter (fun job => K - 1 - step ≤ deadline job)

/-- Capacities read in descending site order, extended by zero beyond the site list. -/
def descendingCapacity {K : ℕ} (capacity : Fin K → ℕ) (step : ℕ) : ℕ :=
  if h : step < K then capacity (Fin.rev ⟨step, h⟩) else 0

omit [DecidableEq J] in
/-- Descending deadline eligibility is nested, including the extension past the final site. -/
theorem descendingAllowed_mono (K : ℕ) (deadline : J → ℕ) :
    Monotone (descendingAllowed K deadline) := by
  intro a b hab job hj
  simp only [descendingAllowed, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  omega

/-- Deadline allocations correspond exactly to successive choices in descending site order. -/
def capacityAllocationNestedEquiv {K : ℕ} (deadline : J → ℕ) (capacity : Fin K → ℕ)
    (hsum : ∑ site, capacity site = Fintype.card J) :
    CapacityAllocation (fun job (site : Fin K) => site.val ≤ deadline job) capacity ≃
      NestedBlockRun.{u, 0} (descendingAllowed K deadline) (descendingCapacity capacity) ∅ 0 K := by
  have hs : ∑ i : Fin K, descendingCapacity capacity i.val = Fintype.card J := by
    simpa only [descendingCapacity, dite_eq_left (Fin.is_lt _), Fin.revPerm_apply] using
      ((Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin K)) capacity).trans hsum)
  refine (allocationBlocksEquiv _ _).trans
    ((allocationBlocksReindex (Fin.revPerm : Equiv.Perm (Fin K)) _ _).trans ?_)
  have he : AllocationBlocks
      (fun job (site : Fin K) => (Fin.revPerm site).val ≤ deadline job)
      (fun site => capacity (Fin.revPerm site)) =
      AllocationBlocks (fun job (site : Fin K) => job ∈ descendingAllowed K deadline site.val)
        (fun site => descendingCapacity capacity site.val) := by
    congr 1
    · funext job site
      apply propext
      simp only [descendingAllowed, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.revPerm_apply, Fin.val_rev]
      omega
    · funext site
      simp only [descendingCapacity, dite_eq_left site.is_lt, Fin.revPerm_apply]
  exact (Equiv.cast he).trans
    ((allocationNestedFamilyEquiv _ _ hs).trans (nestedBlockFamilyEquiv _ _ ∅ 0 K))

/-- The descending binomial product counts all deadline allocations, feasible or infeasible. -/
theorem capacityAllocation_nested_count {K : ℕ} (deadline : J → ℕ)
    (capacity : Fin K → ℕ) (hsum : ∑ site, capacity site = Fintype.card J) :
    Nat.card (CapacityAllocation (fun job (site : Fin K) => site.val ≤ deadline job) capacity) =
      nestedBlockProduct (fun i => (descendingAllowed K deadline i).card)
        (descendingCapacity capacity) 0 0 K := by
  rw [Nat.card_congr (capacityAllocationNestedEquiv deadline capacity hsum)]
  simpa only [Finset.card_empty] using card_nestedBlockRun
    (descendingAllowed K deadline) (descendingCapacity capacity)
    (descendingAllowed_mono K deadline) ∅ 0 K (Finset.empty_subset _)

end Permanents
