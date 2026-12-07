import SchubertSandwich.FlagVarieties.TypeA.Permutations.AdjacentWordLength
import SchubertSandwich.FlagVarieties.TypeA.Permutations.AdjacentTranspositions
import SchubertSandwich.FlagVarieties.TypeA.Permutations.EssentialBigrassmannian
import Mathlib.Data.Fin.Rev

/-!
# Inversion length under permutation operations

Inversion length is invariant under inversion and is subadditive under composition. Relative
longest permutations determine descending words with the corresponding length.
-/

namespace Schubert

namespace FinPermutation

variable {n : ℕ}

/-- Send an inversion of the inverse permutation to the corresponding
inversion of the original permutation. -/
def inverseInversionPair (w : FinPermutation n) (p : Fin n × Fin n) :
    Fin n × Fin n :=
  (w.symm p.2, w.symm p.1)

/-- Inversion number is invariant under inversion of a permutation. -/
theorem length_symm (w : FinPermutation n) :
    length (w.symm : FinPermutation n) = w.length := by
  unfold length
  apply Finset.card_bij (fun p _ => inverseInversionPair w p)
  · intro p hp
    rw [mem_inversionSet_iff] at hp ⊢
    exact ⟨hp.2, by simpa [inverseInversionPair] using hp.1⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    change (w.symm p₁.2, w.symm p₁.1) =
      (w.symm p₂.2, w.symm p₂.1) at heq
    apply Prod.ext
    · exact w.symm.injective (congrArg Prod.snd heq)
    · exact w.symm.injective (congrArg Prod.fst heq)
  · intro p hp
    refine ⟨(w p.2, w p.1), ?_, ?_⟩
    · rw [mem_inversionSet_iff] at hp ⊢
      exact ⟨hp.2, by simpa using hp.1⟩
    · simp [inverseInversionPair]

/-- All strictly ordered pairs of positions. -/
def increasingPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- Increasing position pairs on which the values are also increasing. -/
def noninversionSet (w : FinPermutation n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ w p.1 < w p.2

/-- Every increasing index pair is either an inversion or a noninversion. -/
theorem inversionSet_union_noninversionSet (w : FinPermutation n) :
    w.inversionSet ∪ noninversionSet w = increasingPairs n := by
  ext p
  rw [Finset.mem_union, mem_inversionSet_iff]
  simp only [noninversionSet, increasingPairs, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    rcases lt_or_gt_of_ne (w.injective.ne h.ne) with hv | hv
    · exact Or.inr ⟨h, hv⟩
    · exact Or.inl ⟨h, hv⟩

/-- No increasing index pair is both an inversion and a noninversion. -/
theorem inversionSet_disjoint_noninversionSet (w : FinPermutation n) :
    Disjoint w.inversionSet (noninversionSet w) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  rw [mem_inversionSet_iff] at hp
  simp only [noninversionSet, Finset.mem_filter,
    Finset.mem_univ, true_and] at hq
  exact (not_lt_of_ge hp.2.le) hq.2

/-- Inversions and noninversions partition the finite set of increasing index pairs. -/
theorem increasingPairs_card (w : FinPermutation n) :
    (increasingPairs n).card =
      w.inversionSet.card + (noninversionSet w).card := by
  calc
    (increasingPairs n).card =
        (w.inversionSet ∪ noninversionSet w).card := by
      rw [inversionSet_union_noninversionSet]
    _ = w.inversionSet.card + (noninversionSet w).card :=
      Finset.card_union_of_disjoint
        (inversionSet_disjoint_noninversionSet w)

/-- Composing on the right with the longest permutation exchanges inversions
and noninversions. -/
theorem inversionSet_trans_revPerm (w : FinPermutation n) :
    inversionSet (w.trans (Fin.revPerm : FinPermutation n)) =
      noninversionSet w := by
  ext p
  rw [mem_inversionSet_iff]
  simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev,
    noninversionSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The reversing permutation inverts every increasing index pair. -/
theorem inversionSet_revPerm :
    inversionSet (Fin.revPerm : FinPermutation n) = increasingPairs n := by
  ext p
  rw [mem_inversionSet_iff]
  simp only [Fin.revPerm_apply, Fin.rev_lt_rev,
    increasingPairs, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- The relative permutation carrying the longest element to `w` has the
complementary inversion length. -/
theorem length_longestRelative_add (w : FinPermutation n) :
    length ((Fin.revPerm : FinPermutation n).trans
        (w.symm : FinPermutation n)) + w.length =
      length (Fin.revPerm : FinPermutation n) := by
  have hinv : length (((Fin.revPerm : FinPermutation n).trans
      (w.symm : FinPermutation n)).symm : FinPermutation n) =
      length ((Fin.revPerm : FinPermutation n).trans
        (w.symm : FinPermutation n)) :=
    length_symm _
  have hsymm : (((Fin.revPerm : FinPermutation n).trans
      (w.symm : FinPermutation n)).symm : FinPermutation n) =
      w.trans (Fin.revPerm : FinPermutation n) := by
    ext i
    simp
  rw [← hinv, hsymm]
  unfold length
  rw [inversionSet_trans_revPerm, inversionSet_revPerm]
  have hpartition := increasingPairs_card w
  omega

/-- Applying an adjacent word to an arbitrary starting permutation is the
same as first applying it to the identity and then composing with the start. -/
theorem applyRightAdjacentWord_eq_trans
    (word : List (AdjacentPosition n)) (w : FinPermutation n) :
    applyRightAdjacentWord word w =
      (applyRightAdjacentWord word (Equiv.refl (Fin n))).trans w := by
  induction word generalizing w with
  | nil => rfl
  | cons a word ih =>
      calc
        applyRightAdjacentWord (a :: word) w =
            applyRightAdjacentWord word (w.rightAdjacentSwap a) := rfl
        _ = (applyRightAdjacentWord word (Equiv.refl (Fin n))).trans
            (w.rightAdjacentSwap a) := ih _
        _ = ((applyRightAdjacentWord word (Equiv.refl (Fin n))).trans
              (rightAdjacentSwap (Equiv.refl (Fin n) : FinPermutation n) a)).trans w := by
                ext x
                rfl
        _ = (applyRightAdjacentWord word
              (rightAdjacentSwap (Equiv.refl (Fin n) : FinPermutation n) a)).trans w := by
                rw [ih (rightAdjacentSwap
                  (Equiv.refl (Fin n) : FinPermutation n) a)]
        _ = (applyRightAdjacentWord (a :: word)
              (Equiv.refl (Fin n))).trans w := rfl

/-- Reversing a word of adjacent transpositions inverts the permutation
obtained by applying that word to the identity. -/
theorem applyRightAdjacentWord_reverse_refl
    (word : List (AdjacentPosition n)) :
    applyRightAdjacentWord word.reverse (Equiv.refl (Fin n)) =
      (applyRightAdjacentWord word (Equiv.refl (Fin n))).symm := by
  induction word with
  | nil => rfl
  | cons a tail ih =>
      rw [List.reverse_cons, applyRightAdjacentWord_append]
      simp only [applyRightAdjacentWord_cons, applyRightAdjacentWord_nil]
      rw [ih]
      rw [applyRightAdjacentWord_eq_trans tail
        (rightAdjacentSwap (Equiv.refl (Fin n)) a)]
      ext x
      rfl

/-- If a word sorts `g` to the identity, its product from the identity is
`g⁻¹`. -/
theorem applyRightAdjacentWord.refl_eq_symm
    {word : List (AdjacentPosition n)} {g : FinPermutation n}
    (hword : applyRightAdjacentWord word g = Equiv.refl (Fin n)) :
    applyRightAdjacentWord word (Equiv.refl (Fin n)) =
      (g.symm : FinPermutation n) := by
  rw [applyRightAdjacentWord_eq_trans] at hword
  apply Equiv.ext
  intro x
  have hx := DFunLike.congr_fun hword x
  apply g.injective
  simpa using hx


/-- Inversion length is subadditive under permutation composition.  The
proof realizes the left factor by the reverse of its canonical sorting word
and applies the universal word-length bound from the right factor. -/
theorem length_trans_le (left right : FinPermutation n) :
    length (left.trans right : FinPermutation n) ≤
      left.length + right.length := by
  let sorting := reducedWordToRefl left
  have hproductSorting :
      applyRightAdjacentWord sorting (Equiv.refl (Fin n)) =
        (left.symm : FinPermutation n) :=
    applyRightAdjacentWord.refl_eq_symm
      (apply_reducedWordToRefl left)
  have happly :
      applyRightAdjacentWord sorting (left.trans right) = right := by
    rw [applyRightAdjacentWord_eq_trans, hproductSorting]
    ext x
    simp
  have hbound := length_le_word_length_add_result
    sorting (left.trans right)
  rw [happly, length_reducedWordToRefl] at hbound
  exact hbound

/-- A word achieving the maximal possible length drop is necessarily
descending at every step. -/
theorem isDescendingWord_of_length_eq
    (word : List (AdjacentPosition n)) (w : FinPermutation n)
    (hlength : word.length + (applyRightAdjacentWord word w).length =
      w.length) :
    IsDescendingWord w word := by
  induction word generalizing w with
  | nil => trivial
  | cons a word ih =>
      rw [applyRightAdjacentWord_cons, List.length_cons] at hlength
      rcases descent_or_ascent w a with hdescent | hascent
      · refine ⟨hdescent, ih (w.rightAdjacentSwap a) ?_⟩
        have hdrop := length_rightAdjacentSwap_of_descent w a hdescent
        omega
      · have hrise := length_rightAdjacentSwap_of_ascent w a hascent
        have hbound := length_le_word_length_add_result word
          (w.rightAdjacentSwap a)
        omega

/-- A canonical reduced word descending from the longest permutation to
`w`, constructed by sorting the relative permutation. -/
noncomputable def reducedWordFromLongest (w : FinPermutation n) :
    List (AdjacentPosition n) :=
  reducedWordToRefl
    ((Fin.revPerm : FinPermutation n).trans (w.symm : FinPermutation n))

/-- Applying the canonical descending word to the longest permutation gives `w`. -/
@[simp] private theorem apply_reducedWordFromLongest (w : FinPermutation n) :
    applyRightAdjacentWord (reducedWordFromLongest w)
      (Fin.revPerm : FinPermutation n) = w := by
  let g : FinPermutation n :=
    (Fin.revPerm : FinPermutation n).trans (w.symm : FinPermutation n)
  have hsort : applyRightAdjacentWord (reducedWordFromLongest w) g =
      Equiv.refl (Fin n) := by
    exact apply_reducedWordToRefl g
  have hproduct :=
    applyRightAdjacentWord.refl_eq_symm hsort
  rw [applyRightAdjacentWord_eq_trans]
  rw [hproduct]
  ext x
  simp [g]

/-- The word from the longest permutation has the Coxeter length deficit of its endpoint. -/
@[simp] private theorem length_reducedWordFromLongest (w : FinPermutation n) :
    (reducedWordFromLongest w).length + w.length =
      length (Fin.revPerm : FinPermutation n) := by
  rw [reducedWordFromLongest, length_reducedWordToRefl]
  exact length_longestRelative_add w

end FinPermutation

end Schubert
