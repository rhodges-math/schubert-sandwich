import SchubertSandwich.FlagVarieties.TypeA.Permutations.AdjacentTranspositions
import SchubertSandwich.FlagVarieties.TypeA.Permutations.EssentialBigrassmannian
import Mathlib.Data.Fin.Rev

/-!
# Inversion length under an adjacent swap

A right adjacent swap at a descent decreases inversion length by one, and at an ascent it
increases inversion length by one.
-/

namespace Schubert

namespace FinPermutation

variable {n : ℕ}

/-- An adjacent transposition preserves the order of an increasing pair
unless that pair is exactly the exchanged adjacent pair. -/
theorem adjacentTransposition_lt_of_lt_ne_pair
    (a : AdjacentPosition n) (x y : Fin n)
    (hxy : x < y) (hne : (x, y) ≠ (a.left, a.right)) :
    adjacentTransposition a x < adjacentTransposition a y := by
  by_cases hxl : x = a.left
  · subst x
    by_cases hyr : y = a.right
    · exact (hne (Prod.ext rfl hyr)).elim
    · have hry : a.right < y := by
        change a.left.1 + 1 < y.1
        change a.left.1 < y.1 at hxy
        have hneval : y.1 ≠ a.left.1 + 1 := by
          intro h
          exact hyr (Fin.ext h)
        omega
      have hyl : y ≠ a.left := hxy.ne'
      rw [adjacentTransposition, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hyl hyr]
      exact hry
  · by_cases hxr : x = a.right
    · subst x
      have hyl : y ≠ a.left := (a.left_lt_right.trans hxy).ne'
      have hyr : y ≠ a.right := hxy.ne'
      rw [adjacentTransposition, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hyl hyr]
      exact a.left_lt_right.trans hxy
    · by_cases hyl : y = a.left
      · subst y
        have hxl' : x ≠ a.left := hxy.ne
        have hxr' : x ≠ a.right := by
          intro hx
          subst x
          exact (not_lt_of_ge a.left_lt_right.le) hxy
        rw [adjacentTransposition,
          Equiv.swap_apply_of_ne_of_ne hxl' hxr',
          Equiv.swap_apply_left]
        exact hxy.trans a.left_lt_right
      · by_cases hyr : y = a.right
        · subst y
          have hxlval : x < a.left := by
            change x.1 < a.left.1
            change x.1 < a.left.1 + 1 at hxy
            have hneval : x.1 ≠ a.left.1 := by
              intro h
              exact hxl (Fin.ext h)
            omega
          rw [adjacentTransposition,
            Equiv.swap_apply_of_ne_of_ne hxl hxr,
            Equiv.swap_apply_right]
          exact hxlval
        · rw [adjacentTransposition,
            Equiv.swap_apply_of_ne_of_ne hxl hxr,
            Equiv.swap_apply_of_ne_of_ne hyl hyr]
          exact hxy

/-- Simultaneously exchange both entries of an ordered pair. -/
def adjacentPairSwap (a : AdjacentPosition n) :
    Fin n × Fin n ≃ Fin n × Fin n :=
  (adjacentTransposition a).prodCongr (adjacentTransposition a)

/-- An adjacent transposition acts on both endpoints of an ordered index pair. -/
@[simp] theorem adjacentPairSwap_apply
    (a : AdjacentPosition n) (p : Fin n × Fin n) :
    adjacentPairSwap a p =
      (adjacentTransposition a p.1, adjacentTransposition a p.2) :=
  rfl

/-- Applying the same adjacent transposition twice fixes every ordered index pair. -/
theorem adjacentPairSwap_involutive
    (a : AdjacentPosition n) (p : Fin n × Fin n) :
    adjacentPairSwap a (adjacentPairSwap a p) = p := by
  rcases p with ⟨x, y⟩
  simp [adjacentPairSwap, adjacentTransposition]

/-- The active adjacent pair is sent to the pair with its endpoints reversed. -/
theorem adjacentPairSwap_adjacentPair
    (a : AdjacentPosition n) :
    adjacentPairSwap a (a.left, a.right) = (a.right, a.left) := by
  simp [adjacentPairSwap, adjacentTransposition]

private theorem swapped_inversion_not_adjacentPair
    (w : FinPermutation n) (a : AdjacentPosition n)
    (hdescent : w.HasDescent a.left) {p : Fin n × Fin n}
    (hp : p ∈ (w.rightAdjacentSwap a).inversionSet) :
    p ≠ (a.left, a.right) := by
  intro hpair
  rcases p with ⟨x, y⟩
  simp only [Prod.mk.injEq] at hpair
  rcases hpair with ⟨rfl, rfl⟩
  rw [mem_inversionSet_iff] at hp
  have hdesc := (hasDescent_left_iff w a).mp hdescent
  simp only [rightAdjacentSwap_apply_left,
    rightAdjacentSwap_apply_right] at hp
  exact (not_lt_of_ge hdesc.le) hp.2

/-- The pair involution sends every inversion after removing an adjacent
descent to an old inversion different from the removed adjacent pair. -/
theorem adjacentPairSwap_mem_erase_inversionSet
    (w : FinPermutation n) (a : AdjacentPosition n)
    (hdescent : w.HasDescent a.left) {p : Fin n × Fin n}
    (hp : p ∈ (w.rightAdjacentSwap a).inversionSet) :
    adjacentPairSwap a p ∈ w.inversionSet.erase (a.left, a.right) := by
  rw [Finset.mem_erase]
  have hpdata := (mem_inversionSet_iff (w.rightAdjacentSwap a) p.1 p.2).mp hp
  have hpne := swapped_inversion_not_adjacentPair w a hdescent hp
  constructor
  · intro himage
    have := congrArg (adjacentPairSwap a) himage
    rw [adjacentPairSwap_involutive,
      adjacentPairSwap_adjacentPair] at this
    have horder : p.1 < p.2 := hpdata.1
    rw [this] at horder
    exact (not_lt_of_ge a.left_lt_right.le) horder
  · rw [mem_inversionSet_iff]
    refine ⟨adjacentTransposition_lt_of_lt_ne_pair
      a p.1 p.2 hpdata.1 hpne, ?_⟩
    simpa [rightAdjacentSwap, adjacentPairSwap_apply] using hpdata.2

/-- Conversely, every old inversion except the adjacent descent pulls back
to an inversion after the swap. -/
theorem adjacentPairSwap_mem_swapped_inversions
    (w : FinPermutation n) (a : AdjacentPosition n)
    {p : Fin n × Fin n}
    (hp : p ∈ w.inversionSet.erase (a.left, a.right)) :
    adjacentPairSwap a p ∈ (w.rightAdjacentSwap a).inversionSet := by
  rw [Finset.mem_erase] at hp
  rw [mem_inversionSet_iff]
  refine ⟨adjacentTransposition_lt_of_lt_ne_pair a p.1 p.2
    ((mem_inversionSet_iff w p.1 p.2).mp hp.2).1 hp.1, ?_⟩
  have hvalue := ((mem_inversionSet_iff w p.1 p.2).mp hp.2).2
  simpa [rightAdjacentSwap, adjacentPairSwap_apply,
    adjacentTransposition] using hvalue

/-- Removing an adjacent descent removes exactly one inversion. -/
theorem rightAdjacentSwap.inversion_card_descent
    (w : FinPermutation n) (a : AdjacentPosition n)
    (hdescent : w.HasDescent a.left) :
    (w.rightAdjacentSwap a).inversionSet.card =
      w.inversionSet.card - 1 := by
  classical
  calc
    (w.rightAdjacentSwap a).inversionSet.card =
        (w.inversionSet.erase (a.left, a.right)).card := by
      apply Finset.card_bij
        (fun p _ => adjacentPairSwap a p)
      · intro p hp
        exact adjacentPairSwap_mem_erase_inversionSet w a hdescent hp
      · intro p₁ hp₁ p₂ hp₂ heq
        exact (adjacentPairSwap a).injective heq
      · intro p hp
        refine ⟨adjacentPairSwap a p,
          adjacentPairSwap_mem_swapped_inversions w a hp, ?_⟩
        exact adjacentPairSwap_involutive a p
    _ = w.inversionSet.card - 1 := by
      apply Finset.card_erase_of_mem
      rw [mem_inversionSet_iff]
      exact ⟨a.left_lt_right,
        (hasDescent_left_iff w a).mp hdescent⟩

/-- Coxeter length drops by one at every adjacent right descent. -/
theorem length_rightAdjacentSwap_of_descent
    (w : FinPermutation n) (a : AdjacentPosition n)
    (hdescent : w.HasDescent a.left) :
    (w.rightAdjacentSwap a).length + 1 = w.length := by
  unfold length
  rw [rightAdjacentSwap.inversion_card_descent w a hdescent]
  have hpos : 0 < w.inversionSet.card := by
    have hmem : (a.left, a.right) ∈ w.inversionSet := by
      rw [mem_inversionSet_iff]
      exact ⟨a.left_lt_right,
        (hasDescent_left_iff w a).mp hdescent⟩
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  omega

/-- Swapping the same two adjacent positions twice restores the starting permutation. -/
@[simp] theorem rightAdjacentSwap_involutive
    (w : FinPermutation n) (a : AdjacentPosition n) :
    (w.rightAdjacentSwap a).rightAdjacentSwap a = w := by
  ext x
  simp [rightAdjacentSwap, adjacentTransposition]

/-- Swapping adjacent increasing values creates a descent at their left position. -/
theorem swapped_hasDescent_of_ascent
    (w : FinPermutation n) (a : AdjacentPosition n)
    (hascent : w a.left < w a.right) :
    (w.rightAdjacentSwap a).HasDescent a.left := by
  rw [hasDescent_left_iff]
  simpa using hascent

/-- An adjacent ascent raises inversion length by exactly one. -/
theorem length_rightAdjacentSwap_of_ascent
    (w : FinPermutation n) (a : AdjacentPosition n)
    (hascent : w a.left < w a.right) :
    w.length + 1 = (w.rightAdjacentSwap a).length := by
  have hdrop := length_rightAdjacentSwap_of_descent
    (w.rightAdjacentSwap a) a
    (swapped_hasDescent_of_ascent w a hascent)
  simpa using hdrop

/-- At an adjacent pair, a permutation has either a descent or an ascent. -/
theorem descent_or_ascent
    (w : FinPermutation n) (a : AdjacentPosition n) :
    w.HasDescent a.left ∨ w a.left < w a.right := by
  rcases lt_or_gt_of_ne (w.injective.ne a.left_ne_right) with h | h
  · exact Or.inr h
  · exact Or.inl ((hasDescent_left_iff w a).mpr h)

end FinPermutation

end Schubert
