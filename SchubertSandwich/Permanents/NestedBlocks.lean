import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite

/-! # Choosing unordered job blocks from nested eligible sets

At each site an unordered subset of the remaining eligible jobs fills its capacity. When the
eligible sets are nested, their sizes and the total capacities already filled determine the count.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- An unordered block of the prescribed size taken from the available labelled jobs. -/
abbrev JobBlockChoice (available : Finset J) (capacity : ℕ) :=
  {chosen : Finset J // chosen ⊆ available ∧ chosen.card = capacity}

omit [Fintype J] [DecidableEq J] in
/-- The number of unordered choices is the corresponding binomial coefficient. -/
theorem card_jobBlockChoice (available : Finset J) (capacity : ℕ) :
    Nat.card (JobBlockChoice available capacity) = available.card.choose capacity := by
  let e : JobBlockChoice available capacity ≃ ↥(available.powersetCard capacity) :=
    Equiv.subtypeEquivRight (fun chosen => Finset.mem_powersetCard.symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard]

/-- Fill successive sites by choosing unordered blocks disjoint from the jobs already used. -/
def NestedBlockRun (allowed : ℕ → Finset J) (capacity : ℕ → ℕ)
    (used : Finset J) (start : ℕ) : ℕ → Type _
  | 0 => PUnit
  | count + 1 => Σ chosen : JobBlockChoice (allowed start \ used) (capacity start),
      NestedBlockRun allowed capacity (used ∪ chosen.val) (start + 1) count

/-- Every bounded sequence of finite job-block choices is finite. -/
instance finite_nestedBlockRun (allowed : ℕ → Finset J) (capacity : ℕ → ℕ)
    (used : Finset J) (start count : ℕ) :
    Finite (NestedBlockRun allowed capacity used start count) := by
  induction count generalizing start used with
  | zero => change Finite PUnit; infer_instance
  | succ count ih =>
      change Finite (Σ chosen : JobBlockChoice (allowed start \ used) (capacity start),
        NestedBlockRun allowed capacity (used ∪ chosen.val) (start + 1) count)
      let (chosen : JobBlockChoice (allowed start \ used) (capacity start)) :
          Fintype (NestedBlockRun allowed capacity (used ∪ chosen.val) (start + 1) count) := by
        have := ih (used ∪ chosen.val) (start + 1)
        exact Fintype.ofFinite _
      infer_instance

/-- Multiply the binomial choices after subtracting all previously filled capacities. -/
def nestedBlockProduct (allowedCard capacity : ℕ → ℕ) (used start : ℕ) : ℕ → ℕ
  | 0 => 1
  | count + 1 => (allowedCard start - used).choose (capacity start) *
      nestedBlockProduct allowedCard capacity (used + capacity start) (start + 1) count

/-- With nested eligibility, prefixes of equal size have the same number of completions. -/
theorem card_nestedBlockRun (allowed : ℕ → Finset J) (capacity : ℕ → ℕ)
    (hmono : Monotone allowed) (used : Finset J) (start count : ℕ)
    (hused : used ⊆ allowed start) :
    Nat.card (NestedBlockRun allowed capacity used start count) =
      nestedBlockProduct (fun i => (allowed i).card) capacity used.card start count := by
  induction count generalizing start used with
  | zero =>
      simp only [NestedBlockRun, nestedBlockProduct, Nat.card_eq_fintype_card, Fintype.card_punit]
  | succ count ih =>
      change Nat.card (Σ chosen : JobBlockChoice (allowed start \ used) (capacity start),
        NestedBlockRun allowed capacity (used ∪ chosen.val) (start + 1) count) = _
      rw [Nat.card_sigma]
      have htail (chosen : JobBlockChoice (allowed start \ used) (capacity start)) :
          Nat.card (NestedBlockRun allowed capacity (used ∪ chosen.val) (start + 1) count) =
            nestedBlockProduct (fun i => (allowed i).card) capacity
              (used.card + capacity start) (start + 1) count := by
        have hchosen : chosen.val ⊆ allowed start :=
          fun _ hj => (Finset.mem_sdiff.mp (chosen.property.1 hj)).1
        have hnext : used ∪ chosen.val ⊆ allowed (start + 1) :=
          (Finset.union_subset hused hchosen).trans (hmono (Nat.le_succ start))
        have hdisjoint : Disjoint used chosen.val := by
          apply Finset.disjoint_left.mpr
          intro job hj hchosen
          exact (Finset.mem_sdiff.mp (chosen.property.1 hchosen)).2 hj
        rw [ih _ _ hnext, Finset.card_union_of_disjoint hdisjoint, chosen.property.2]
      simp only [htail, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nestedBlockProduct]
      rw [← Nat.card_eq_fintype_card, card_jobBlockChoice, Finset.card_sdiff_of_subset hused]
      simp only [Nat.cast_id]

end Permanents
