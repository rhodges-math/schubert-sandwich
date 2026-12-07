import SchubertSandwich.FlagVarieties.TypeA.Permutations.AdjacentLength
import Mathlib.Data.List.OfFn

/-!
# Canonical reduced words from the least right descent

At each step the least right descent is removed. The inversion length drops
by one, so the sorting procedure terminates after exactly that many steps.
Reversing the removal list gives the prescribed reduced word from the identity.

## Main definitions

* `adjacentPositionOfIndex` identifies a disk-word label with an adjacent pair.
* `rightDescentIndices` is the finite set of right descent labels.
* `canonicalSortingWord` repeatedly removes its least member.
* `canonicalReducedWord` reverses that removal list.

## Main results

* `canonicalSortingWord_spec` proves sorting and exact inversion length.
* `canonicalReducedWord_product` proves the product is the original permutation.
-/

namespace Schubert.FinPermutation

variable {n : ℕ}

/-- The adjacent pair labeled by an index from zero through `n - 2`. -/
def adjacentPositionOfIndex (i : Fin (n - 1)) : AdjacentPosition n where
  left := ⟨i.val, by have := i.isLt; omega⟩
  hasRight := by
    change i.val + 1 < n
    have := i.isLt
    omega

/-- The disk-word label of an adjacent coordinate pair. -/
def adjacentIndex (a : AdjacentPosition n) : Fin (n - 1) :=
  ⟨a.left.val, by have := a.hasRight; omega⟩

/-- Recovering the adjacent pair from its disk label returns the original pair. -/
@[simp] theorem adjacentPositionOfIndex_adjacentIndex (a : AdjacentPosition n) :
    adjacentPositionOfIndex (adjacentIndex a) = a := by
  apply AdjacentPosition.ext
  exact Fin.ext rfl

/-- Reading the label of its adjacent pair returns the original disk label. -/
@[simp] theorem adjacentIndex_adjacentPositionOfIndex (i : Fin (n - 1)) :
    adjacentIndex (adjacentPositionOfIndex i) = i := Fin.ext rfl

/-- The right descent indices, with their usual increasing order. -/
def rightDescentIndices (w : FinPermutation n) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun i =>
    w (adjacentPositionOfIndex i).right < w (adjacentPositionOfIndex i).left

/-- Membership in the computable descent set is the carried descent predicate. -/
theorem mem_rightDescentIndices_iff (w : FinPermutation n) (i : Fin (n - 1)) :
    i ∈ rightDescentIndices w ↔ w.HasDescent (adjacentPositionOfIndex i).left := by
  simp only [rightDescentIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    hasDescent_left_iff]

/-- The least right descent when the descent set is nonempty. -/
def leastRightDescent (w : FinPermutation n) (h : (rightDescentIndices w).Nonempty) :
    Fin (n - 1) := (rightDescentIndices w).min' h

/-- The chosen least label is a right descent. -/
theorem hasDescent_leastRightDescent (w : FinPermutation n)
    (h : (rightDescentIndices w).Nonempty) :
    w.HasDescent (adjacentPositionOfIndex (leastRightDescent w h)).left :=
  (mem_rightDescentIndices_iff w _).mp (Finset.min'_mem _ h)

/-- The chosen label is no larger than any right descent. -/
theorem leastRightDescent_le (w : FinPermutation n) (h : (rightDescentIndices w).Nonempty)
    (i : Fin (n - 1)) (hi : i ∈ rightDescentIndices w) : leastRightDescent w h ≤ i :=
  Finset.min'_le _ i hi

/-- A permutation without a right descent is the identity. -/
theorem eq_refl_of_no_rightDescentIndices (w : FinPermutation n)
    (h : ¬ (rightDescentIndices w).Nonempty) : w = Equiv.refl (Fin n) := by
  apply eq_refl_of_no_descent w
  intro i hi
  obtain ⟨j, hj, hdesc⟩ := hi
  let a : Fin (n - 1) := ⟨i.val, by have := j.isLt; omega⟩
  have hleft : (adjacentPositionOfIndex a).left = i := Fin.ext rfl
  apply h
  refine ⟨a, ?_⟩
  apply (mem_rightDescentIndices_iff w a).mpr
  exact ⟨j, by rw [hleft]; exact hj, by rw [hleft]; exact hdesc⟩

/-- Repeatedly remove the least right descent, recording its disk-word label. -/
def canonicalSortingWord (w : FinPermutation n) : List (Fin (n - 1)) :=
  if h : (rightDescentIndices w).Nonempty then
    leastRightDescent w h :: canonicalSortingWord
      (w.rightAdjacentSwap (adjacentPositionOfIndex (leastRightDescent w h)))
  else []
termination_by w.length
decreasing_by
  have hdrop := length_rightAdjacentSwap_of_descent w
    (adjacentPositionOfIndex (leastRightDescent w h)) (hasDescent_leastRightDescent w h)
  omega

/-- A nonempty descent set supplies precisely the next least-descent removal step. -/
theorem canonicalSortingWord_cons (w : FinPermutation n)
    (h : (rightDescentIndices w).Nonempty) :
    canonicalSortingWord w = leastRightDescent w h :: canonicalSortingWord
      (w.rightAdjacentSwap (adjacentPositionOfIndex (leastRightDescent w h))) := by
  rw [canonicalSortingWord, dite_eq_left h]

/-- Without a right descent the removal list is empty. -/
theorem canonicalSortingWord_nil (w : FinPermutation n)
    (h : ¬ (rightDescentIndices w).Nonempty) : canonicalSortingWord w = [] := by
  rw [canonicalSortingWord, dite_eq_right h]

/-- The least-descent removal list sorts the permutation and has exactly its inversion length. -/
theorem canonicalSortingWord_spec (w : FinPermutation n) :
    applyRightAdjacentWord ((canonicalSortingWord w).map adjacentPositionOfIndex) w =
      Equiv.refl (Fin n) ∧ (canonicalSortingWord w).length = w.length := by
  generalize hm : w.length = m
  induction m using Nat.strong_induction_on generalizing w with
  | h m ih =>
    by_cases hd : (rightDescentIndices w).Nonempty
    · let a := adjacentPositionOfIndex (leastRightDescent w hd)
      have hdrop := length_rightAdjacentSwap_of_descent w a
        (hasDescent_leastRightDescent w hd)
      obtain ⟨happly, hlength⟩ := ih (w.rightAdjacentSwap a).length (by omega)
        (w.rightAdjacentSwap a) rfl
      rw [canonicalSortingWord_cons w hd, List.map_cons,
        applyRightAdjacentWord_cons, List.length_cons]
      refine ⟨happly, ?_⟩
      change (canonicalSortingWord (w.rightAdjacentSwap a)).length + 1 = m
      omega
    · rw [canonicalSortingWord_nil w hd]
      have hw := eq_refl_of_no_rightDescentIndices w hd
      change w = Equiv.refl (Fin n) ∧ 0 = m
      exact ⟨hw, by rw [← hm, hw, length_refl]⟩

/-- The prescribed reduced word, obtained by reversing the least-descent removal list. -/
def canonicalReducedWord (w : FinPermutation n) : List (Fin (n - 1)) :=
  (canonicalSortingWord w).reverse

/-- The canonical reduced word has exactly the inversion length of the permutation. -/
theorem canonicalReducedWord_length (w : FinPermutation n) :
    (canonicalReducedWord w).length = w.length := by
  rw [canonicalReducedWord, List.length_reverse]
  exact (canonicalSortingWord_spec w).2


/-- Multiplying the canonical adjacent generators from the identity gives the permutation. -/
theorem canonicalReducedWord_product (w : FinPermutation n) :
    applyRightAdjacentWord ((canonicalReducedWord w).map adjacentPositionOfIndex)
      (Equiv.refl (Fin n)) = w := by
  rw [canonicalReducedWord, List.map_reverse, applyRightAdjacentWord_reverse_refl,
    applyRightAdjacentWord.refl_eq_symm (canonicalSortingWord_spec w).1,
    Equiv.symm_symm]

/-- Reading canonical word labels through their finite indices gives the same permutation
product. -/
theorem canonicalReducedWord_ofFn_product (w : FinPermutation n) :
    applyRightAdjacentWord (List.ofFn (fun i : Fin (canonicalReducedWord w).length =>
      adjacentPositionOfIndex ((canonicalReducedWord w).get i))) (Equiv.refl (Fin n)) = w := by
  have hword : List.ofFn (fun i : Fin (canonicalReducedWord w).length =>
      adjacentPositionOfIndex ((canonicalReducedWord w).get i)) =
      (canonicalReducedWord w).map adjacentPositionOfIndex := by
    change List.ofFn (adjacentPositionOfIndex ∘ (canonicalReducedWord w).get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [hword, canonicalReducedWord_product]

/-- The indexed canonical adjacent word has length equal to its product's inversion count. -/
theorem canonicalReducedWord_ofFn_reduced (w : FinPermutation n) :
    (applyRightAdjacentWord (List.ofFn (fun i : Fin (canonicalReducedWord w).length =>
      adjacentPositionOfIndex ((canonicalReducedWord w).get i))) (Equiv.refl (Fin n))).length =
        (canonicalReducedWord w).length := by
  rw [canonicalReducedWord_ofFn_product, canonicalReducedWord_length]
end Schubert.FinPermutation
