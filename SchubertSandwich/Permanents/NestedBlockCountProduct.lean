import SchubertSandwich.Permanents.NestedBlockCount
import Mathlib.Algebra.BigOperators.Fin

/-! # The descending binomial formula

Unfolding the recursive block count subtracts exactly the capacities of
the sites already filled. Reversing the indices expresses these as the
strictly later sites in the original deadline order.
-/

namespace Permanents

open scoped BigOperators

/-- Successive binomial choices form the product with their preceding capacity sums. -/
theorem nestedBlockProduct_eq_prod (allowedCard capacity : ℕ → ℕ)
    (used start count : ℕ) :
    nestedBlockProduct allowedCard capacity used start count =
      ∏ i ∈ Finset.range count,
        (allowedCard (start + i) -
          (used + ∑ j ∈ Finset.range i, capacity (start + j))).choose (capacity (start + i)) := by
  induction count generalizing used start with
  | zero => simp only [nestedBlockProduct, Finset.range_zero, Finset.prod_empty]
  | succ count ih =>
      rw [nestedBlockProduct, ih, Finset.prod_range_succ']
      simp only [Nat.add_zero, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
      rw [mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp only [Finset.sum_range_succ', Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
        Nat.add_zero]

noncomputable section

universe u

variable {J : Type u} [Fintype J] [DecidableEq J]

/-- A descending prefix consists precisely of the capacities at strictly later original sites. -/
theorem descendingCapacity_prefix {K : ℕ} (capacity : Fin K → ℕ) (i : Fin K) :
    (∑ j ∈ Finset.range i.val, descendingCapacity capacity j) =
      ∑ later : Fin K, if i.rev < later then capacity later else 0 := by
  have hfilter : (Finset.range K).filter (fun j => j < i.val) = Finset.range i.val := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  calc
    _ = ∑ j ∈ Finset.range K,
        if j < i.val then descendingCapacity capacity j else 0 := by
      rw [← Finset.sum_filter, hfilter]
    _ = ∑ j : Fin K, if j.val < i.val then descendingCapacity capacity j.val else 0 := by
      exact (Fin.sum_univ_eq_sum_range _ K).symm
    _ = ∑ j : Fin K, if i.rev < j.rev then capacity j.rev else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [descendingCapacity, dite_eq_left j.is_lt, Fin.rev_lt_rev]
      rfl
    _ = _ := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin K))
      (fun later => if i.rev < later then capacity later else 0)

/-- Deadline allocations are counted by the product of the descending binomial choices. -/
theorem capacityAllocation_count_product {K : ℕ} (deadline : J → ℕ)
    (capacity : Fin K → ℕ) (hsum : ∑ site, capacity site = Fintype.card J) :
    Nat.card (CapacityAllocation (fun job (site : Fin K) => site.val ≤ deadline job) capacity) =
      ∏ site : Fin K,
        ((Finset.univ.filter (fun job => site.val ≤ deadline job)).card -
          ∑ later : Fin K, if site < later then capacity later else 0).choose (capacity site) := by
  classical
  rw [capacityAllocation_nested_count deadline capacity hsum, nestedBlockProduct_eq_prod]
  simp only [Nat.zero_add]
  rw [← Fin.prod_univ_eq_prod_range]
  calc
    _ = ∏ i : Fin K,
        ((Finset.univ.filter (fun job => i.rev.val ≤ deadline job)).card -
          ∑ later : Fin K, if i.rev < later then capacity later else 0).choose
            (capacity i.rev) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [descendingCapacity_prefix capacity i]
      simp only [descendingAllowed, descendingCapacity, dite_eq_left i.is_lt, Fin.val_rev]
      congr 2
      congr 1
      ext job
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    _ = _ := Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin K))
      (fun site =>
        ((Finset.univ.filter (fun job => site.val ≤ deadline job)).card -
          ∑ later : Fin K, if site < later then capacity later else 0).choose (capacity site))

end

end Permanents
