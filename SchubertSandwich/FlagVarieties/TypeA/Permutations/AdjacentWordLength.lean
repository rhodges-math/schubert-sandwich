import SchubertSandwich.FlagVarieties.TypeA.Permutations.AdjacentSwapLength
import SchubertSandwich.FlagVarieties.TypeA.Permutations.AdjacentTranspositions
import SchubertSandwich.FlagVarieties.TypeA.Permutations.EssentialBigrassmannian
import Mathlib.Data.Fin.Rev

/-!
# Adjacent sorting words and their lengths

Successive adjacent swaps define the action of a word on a permutation. Descending words remove
one inversion per step, and a reduced sorting word reaches the identity.
-/

namespace Schubert

namespace FinPermutation

variable {n : ℕ}

/-- Apply a word of adjacent transpositions by successive right swaps. -/
def applyRightAdjacentWord
    (word : List (AdjacentPosition n)) (w : FinPermutation n) :
    FinPermutation n :=
  word.foldl rightAdjacentSwap w

/-- The empty sequence of adjacent right swaps leaves a permutation unchanged. -/
@[simp] theorem applyRightAdjacentWord_nil (w : FinPermutation n) :
    applyRightAdjacentWord [] w = w :=
  rfl

/-- A nonempty adjacent word first swaps its head positions and then applies its tail. -/
@[simp] theorem applyRightAdjacentWord_cons
    (a : AdjacentPosition n) (word : List (AdjacentPosition n))
    (w : FinPermutation n) :
    applyRightAdjacentWord (a :: word) w =
      applyRightAdjacentWord word (w.rightAdjacentSwap a) :=
  rfl

/-- Concatenated adjacent words act successively, with the left word applied first. -/
theorem applyRightAdjacentWord_append
    (u v : List (AdjacentPosition n)) (w : FinPermutation n) :
    applyRightAdjacentWord (u ++ v) w =
      applyRightAdjacentWord v (applyRightAdjacentWord u w) := by
  simp [applyRightAdjacentWord, List.foldl_append]


/-- No adjacent word can lower inversion length by more than its number of
letters. -/
theorem length_le_word_length_add_result
    (word : List (AdjacentPosition n)) (w : FinPermutation n) :
    w.length ≤ word.length + (applyRightAdjacentWord word w).length := by
  induction word generalizing w with
  | nil => simp
  | cons a word ih =>
      rw [applyRightAdjacentWord_cons, List.length_cons]
      have hrest := ih (w.rightAdjacentSwap a)
      rcases descent_or_ascent w a with hdescent | hascent
      · have hdrop := length_rightAdjacentSwap_of_descent w a hdescent
        omega
      · have hrise := length_rightAdjacentSwap_of_ascent w a hascent
        omega

/-- No adjacent word can increase inversion length by more than its number of letters. -/
theorem length_result_le_length_add_word (word : List (AdjacentPosition n))
    (w : FinPermutation n) :
    (applyRightAdjacentWord word w).length ≤ w.length + word.length := by
  induction word generalizing w with
  | nil => simp only [applyRightAdjacentWord_nil, List.length_nil, Nat.add_zero, le_refl]
  | cons a word ih =>
    rw [applyRightAdjacentWord_cons, List.length_cons]
    have hrest := ih (w.rightAdjacentSwap a)
    rcases descent_or_ascent w a with hdescent | hascent
    · have hdrop := length_rightAdjacentSwap_of_descent w a hdescent
      omega
    · have hrise := length_rightAdjacentSwap_of_ascent w a hascent
      omega
/-- Every letter of a descending word is a descent at the stage where it is
applied. -/
def IsDescendingWord :
    FinPermutation n → List (AdjacentPosition n) → Prop
  | _, [] => True
  | w, a :: word =>
      w.HasDescent a.left ∧ IsDescendingWord (w.rightAdjacentSwap a) word

/-- A descending word lowers inversion length by exactly its number of
letters. -/
theorem applyRightAdjacentWord.length_descending
    (word : List (AdjacentPosition n)) (w : FinPermutation n)
    (h : IsDescendingWord w word) :
    word.length + (applyRightAdjacentWord word w).length = w.length := by
  induction word generalizing w with
  | nil => simp
  | cons a word ih =>
      rcases h with ⟨hdescent, hrest⟩
      change (word.length + 1) +
        (applyRightAdjacentWord word (w.rightAdjacentSwap a)).length =
          w.length
      have hi := ih (w.rightAdjacentSwap a) hrest
      have hdrop := length_rightAdjacentSwap_of_descent w a hdescent
      omega


/-- The identity permutation has no inversions. -/
@[simp] theorem length_refl (n : ℕ) :
    length (Equiv.refl (Fin n) : FinPermutation n) = 0 := by
  unfold length
  apply Finset.card_eq_zero.mpr
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_inversionSet_iff] at hp
  exact (not_lt_of_ge hp.1.le) hp.2

/-- In a reduced word ending in one adjacent letter, the prefix is reduced
and its final step ascends. -/
theorem reduced_append_prefix_and_ascent (word : List (AdjacentPosition n))
    (a : AdjacentPosition n)
    (hred : (applyRightAdjacentWord (word ++ [a]) (Equiv.refl (Fin n))).length =
      (word ++ [a]).length) :
    (applyRightAdjacentWord word (Equiv.refl (Fin n))).length = word.length ∧
      applyRightAdjacentWord word (Equiv.refl (Fin n)) a.left <
        applyRightAdjacentWord word (Equiv.refl (Fin n)) a.right := by
  let w := applyRightAdjacentWord word (Equiv.refl (Fin n))
  have hlen : (w.rightAdjacentSwap a).length = word.length + 1 := by
    simpa only [applyRightAdjacentWord_append, applyRightAdjacentWord_cons,
      applyRightAdjacentWord_nil, List.length_append, List.length_singleton] using hred
  have hbound : w.length ≤ word.length := by
    simpa only [length_refl, zero_add] using
      length_result_le_length_add_word word (Equiv.refl (Fin n))
  rcases descent_or_ascent w a with hd | ha
  · have hdrop := length_rightAdjacentSwap_of_descent w a hd
    omega
  · have hrise := length_rightAdjacentSwap_of_ascent w a ha
    refine ⟨?_, ha⟩
    change w.length = word.length
    omega
/-- A finite permutation has no inversions exactly when it is the identity. -/
theorem eq_refl_of_length_eq_zero (w : FinPermutation n)
    (hzero : w.length = 0) : w = Equiv.refl (Fin n) := by
  by_contra hne
  obtain ⟨i, j, hj, hdescent⟩ := exists_descent_of_ne_refl w hne
  have hinv : (i, j) ∈ w.inversionSet := by
    rw [mem_inversionSet_iff]
    have hij : i < j := by
      change i.1 < j.1
      omega
    exact ⟨hij, hdescent⟩
  have hpos : 0 < w.length := by
    exact Finset.card_pos.mpr ⟨(i, j), hinv⟩
  omega

/-- Every permutation admits a word of exactly its inversion length which
sorts it to the identity.  Thus the inversion statistic is the Coxeter word
length for the adjacent generators. -/
theorem exists_reducedWord_to_refl (w : FinPermutation n) :
    ∃ word : List (AdjacentPosition n),
      applyRightAdjacentWord word w = Equiv.refl (Fin n) ∧
        word.length = w.length := by
  generalize hm : w.length = m
  induction m using Nat.strong_induction_on generalizing w with
  | h m ih =>
      by_cases hw : w = Equiv.refl (Fin n)
      · subst w
        refine ⟨[], rfl, ?_⟩
        simpa [length_refl] using hm
      · obtain ⟨i, hi⟩ := exists_descent_of_ne_refl w hw
        rcases hi with ⟨j, hj, hdesc⟩
        let a : AdjacentPosition n :=
          { left := i
            hasRight := by
              rw [← hj]
              exact j.isLt }
        have ha : w.HasDescent a.left := ⟨j, hj, hdesc⟩
        have hdrop := length_rightAdjacentSwap_of_descent w a ha
        have hlt : (w.rightAdjacentSwap a).length < m := by
          omega
        obtain ⟨word, hword, hwordLength⟩ :=
          ih (w.rightAdjacentSwap a).length hlt
            (w.rightAdjacentSwap a) rfl
        refine ⟨a :: word, hword, ?_⟩
        simp only [List.length_cons]
        omega

/-- An adjacent sorting word whose length equals the inversion count. -/
noncomputable def reducedWordToRefl (w : FinPermutation n) :
    List (AdjacentPosition n) :=
  Classical.choose (exists_reducedWord_to_refl w)

/-- The chosen descending adjacent word sorts its starting permutation to the identity. -/
@[simp] theorem apply_reducedWordToRefl (w : FinPermutation n) :
    applyRightAdjacentWord (reducedWordToRefl w) w =
      Equiv.refl (Fin n) :=
  (Classical.choose_spec (exists_reducedWord_to_refl w)).1

/-- The chosen sorting word has one adjacent swap for each inversion of the permutation. -/
@[simp] theorem length_reducedWordToRefl (w : FinPermutation n) :
    (reducedWordToRefl w).length = w.length :=
  (Classical.choose_spec (exists_reducedWord_to_refl w)).2

end FinPermutation

end Schubert
