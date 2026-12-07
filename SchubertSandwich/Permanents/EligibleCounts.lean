import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! # Prefix deadlines and the number of eligible jobs

For jobs allowed up to a deadline, every job assigned to a later site was also eligible earlier.
Subtracting the capacities already filled leaves the site's capacity plus the suffix excess.
-/

namespace Permanents

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- Eligible deadline jobs minus the capacities of the sites already filled to the right. -/
def eligibleCount (ending capacity : I → ℤ) (site : I) : ℤ :=
  (∑ later, if site ≤ later then ending later else 0) -
    ∑ later, if site < later then capacity later else 0

/-- The eligible count is the local capacity plus the suffix sum of deadline excesses. -/
theorem eligibleCount_eq (capacity excess : I → ℤ) (site : I) :
    eligibleCount (fun later => capacity later + excess later) capacity site =
      capacity site + ∑ later, if site ≤ later then excess later else 0 := by
  unfold eligibleCount
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ later, ((if later = site then capacity site else 0) +
        if site ≤ later then excess later else 0) := by
      apply Finset.sum_congr rfl
      intro later _
      by_cases heq : later = site
      · subst later
        simp
      · by_cases hlt : site < later
        · simp only [hlt.le, hlt, heq, ↓reduceIte, zero_add]
          ring
        · have hle : ¬site ≤ later := fun h => hlt (lt_of_le_of_ne h (Ne.symm heq))
          simp only [hle, hlt, heq, ↓reduceIte, sub_zero, zero_add]
    _ = capacity site + ∑ later, if site ≤ later then excess later else 0 := by
      rw [Finset.sum_add_distrib]
      simp

/-- After the last nonzero excess, a suffix sum is precisely that last excess. -/
theorem suffixExcess_eq_last (excess : I → ℤ) (site : I)
    (hlater : ∀ later, site < later → excess later = 0) :
    (∑ later, if site ≤ later then excess later else 0) = excess site := by
  rw [Finset.sum_eq_single site]
  · simp
  · intro later _ hne
    by_cases hle : site ≤ later
    · simp only [hle, ↓reduceIte, hlater later (lt_of_le_of_ne hle (Ne.symm hne))]
    · simp only [hle, ↓reduceIte]
  · simp

end Permanents
