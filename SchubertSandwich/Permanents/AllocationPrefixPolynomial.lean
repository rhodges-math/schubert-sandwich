import SchubertSandwich.Permanents.AllocationPolynomial
import Mathlib.Tactic

/-! # Polynomial factors for consecutive site intervals

The sum of variables on an interval is the difference of its two prefix sums.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

/-- The sum of the variables of sites strictly before a natural cut. -/
def allocationPrefix (sites cut : ℕ) : MvPolynomial (Fin sites) ℤ :=
  ∑ site, if site.val < cut then MvPolynomial.X site else 0

/-- A job's interval factor is exactly the difference of its right and left prefix sums. -/
theorem allocationPrefix_sub (sites left right : ℕ) (hordered : left ≤ right) :
    allocationPrefix sites right - allocationPrefix sites left =
      ∑ site : Fin sites,
        if left ≤ site.val ∧ site.val < right then MvPolynomial.X site else 0 := by
  unfold allocationPrefix
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro site _
  by_cases hleft : site.val < left
  · have hright : site.val < right := hleft.trans_le hordered
    simp only [hleft, hright, Nat.not_le_of_lt hleft, false_and, ↓reduceIte, sub_self]
  · by_cases hright : site.val < right
    · simp only [hleft, hright, Nat.le_of_not_lt hleft, true_and, ↓reduceIte, sub_zero]
    · simp only [hleft, hright, and_false, ↓reduceIte, sub_self]

end Permanents
