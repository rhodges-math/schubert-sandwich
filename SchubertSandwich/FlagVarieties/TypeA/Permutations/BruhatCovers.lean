import SchubertSandwich.FlagVarieties.TypeA.Permutations.Bruhat
import SchubertSandwich.FlagVarieties.TypeA.Permutations.AdjacentTranspositions

/-!
# Strict Bruhat comparison and covers

The definitions use the already verified rank-matrix partial order.  The final
lemmas isolate the exact order-theoretic fact used in the proof for essential
permutations: every proper lower neighbor of an essential permutation belongs
to the principal interval below the ambient permutation.
-/

namespace Schubert

namespace FinPermutation

variable {n : ℕ}

/-- Strict strong Bruhat comparison. -/
def StrongBruhatLT (u v : FinPermutation n) : Prop :=
  u ≤ᴮ v ∧ u ≠ v

/-- The strict strong Bruhat order on permutations of `Fin n`. -/
infix:50 " <ᴮ " => StrongBruhatLT

/-- No permutation lies strictly below itself in strong Bruhat order. -/
theorem strongBruhatLT_irrefl (w : FinPermutation n) : ¬ w <ᴮ w := by
  intro h
  exact h.2 rfl

/-- Two successive strict strong Bruhat comparisons give a strict comparison of the endpoints. -/
theorem strongBruhatLT_trans {u v w : FinPermutation n}
    (huv : u <ᴮ v) (hvw : v <ᴮ w) : u <ᴮ w := by
  refine ⟨strongBruhat_trans huv.1 hvw.1, ?_⟩
  intro huw
  have hwv : w ≤ᴮ v := by simpa [huw] using huv.1
  exact hvw.2 (strongBruhat_antisymm hvw.1 hwv)

/-- A permutation agreeing with `w` away from two adjacent positions is
either `w` or the permutation obtained by swapping those positions. -/
private theorem eq_or_eq_rightAdjacentSwap_of_eq_outside
    (w z : FinPermutation n) (a : AdjacentPosition n)
    (houtside : ∀ k, k ≠ a.left → k ≠ a.right → z k = w k) :
    z = w ∨ z = w.rightAdjacentSwap a := by
  have hspecial (x : Fin n) (hx : x = a.left ∨ x = a.right) :
      z x = w a.left ∨ z x = w a.right := by
    let j := w.symm (z x)
    have hwj : w j = z x := by simp [j]
    by_cases hjl : j = a.left
    · left
      simpa [hjl] using hwj.symm
    · by_cases hjr : j = a.right
      · right
        simpa [hjr] using hwj.symm
      · have hzj : z j = w j := houtside j hjl hjr
        have hjx : j = x := z.injective (hzj.trans hwj)
        rcases hx with rfl | rfl <;> contradiction
  rcases hspecial a.left (Or.inl rfl) with hll | hlr
  · left
    apply Equiv.ext
    intro k
    by_cases hkl : k = a.left
    · simpa [hkl] using hll
    · by_cases hkr : k = a.right
      · subst k
        rcases hspecial a.right (Or.inr rfl) with hrl | hrr
        · exact False.elim (a.left_ne_right (z.injective (hrl.trans hll.symm)).symm)
        · exact hrr
      · exact houtside k hkl hkr
  · right
    apply Equiv.ext
    intro k
    by_cases hkl : k = a.left
    · subst k
      simpa using hlr
    · by_cases hkr : k = a.right
      · subst k
        rcases hspecial a.right (Or.inr rfl) with hrl | hrr
        · simpa using hrl
        · exact False.elim (a.left_ne_right (z.injective (hrr.trans hlr.symm)).symm)
      · rw [rightAdjacentSwap_apply_of_ne w a k hkl hkr]
        exact houtside k hkl hkr

end FinPermutation

end Schubert
