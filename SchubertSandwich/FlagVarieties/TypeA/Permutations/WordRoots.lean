import SchubertSandwich.FlagVarieties.TypeA.Permutations.CanonicalWords
import Mathlib.Data.List.NodupEquivFin

/-!
# The positive roots of the canonical reduced word

A right-descent removal deletes precisely the corresponding inverse inversion.
Reversing these removals therefore enumerates each positive root occurring in
the reduced word once. These are the matrix positions used when signed swaps
are moved to the right in the open-cell matrix factorization.
-/

namespace Schubert.FinPermutation

variable {n : ℕ}

/-- Inverting a right adjacent swap exchanges the two corresponding inverse values. -/
theorem symm_rightAdjacentSwap_apply (w : FinPermutation n) (a : AdjacentPosition n)
    (x : Fin n) :
    (w.rightAdjacentSwap a).symm x = adjacentTransposition a (w.symm x) := by
  change (adjacentTransposition a).symm (w.symm x) = _
  simp only [adjacentTransposition, Equiv.symm_swap]

/-- Removing a right descent deletes one root from the inverse inversion set. -/
theorem rightAdjacentSwap.inverse_inversions_descent (w : FinPermutation n)
    (a : AdjacentPosition n) (hdescent : w.HasDescent a.left) :
    (inversionSet (w.rightAdjacentSwap a).symm) =
      (inversionSet w.symm).erase (w a.right, w a.left) := by
  classical
  have hdesc := (hasDescent_left_iff w a).mp hdescent
  have hroot : (w a.right, w a.left) ∈ (inversionSet w.symm) := by
    rw [mem_inversionSet_iff]
    exact ⟨hdesc, by simpa only [Equiv.symm_apply_apply] using a.left_lt_right⟩
  have hsub : (inversionSet (w.rightAdjacentSwap a).symm) ⊆
      (inversionSet w.symm).erase (w a.right, w a.left) := by
    rintro ⟨x, y⟩ hp
    have hdata := (mem_inversionSet_iff _ x y).mp hp
    have hnew : adjacentTransposition a (w.symm y) <
        adjacentTransposition a (w.symm x) := by
      simpa only [symm_rightAdjacentSwap_apply] using hdata.2
    have hne : (adjacentTransposition a (w.symm y),
        adjacentTransposition a (w.symm x)) ≠ (a.left, a.right) := by
      intro heq
      have hy := congrArg (fun p : Fin n × Fin n => adjacentTransposition a p.1) heq
      have hx := congrArg (fun p : Fin n × Fin n => adjacentTransposition a p.2) heq
      simp only [adjacentTransposition, Equiv.swap_apply_self, Equiv.swap_apply_left,
        Equiv.swap_apply_right] at hy hx
      have hy' : y = w a.right := by simpa only [Equiv.apply_symm_apply] using congrArg w hy
      have hx' : x = w a.left := by simpa only [Equiv.apply_symm_apply] using congrArg w hx
      rw [hx', hy'] at hdata
      exact hdesc.asymm hdata.1
    have hold := adjacentTransposition_lt_of_lt_ne_pair a _ _ hnew hne
    have hinv : w.symm y < w.symm x := by
      simpa only [adjacentTransposition, Equiv.swap_apply_self] using hold
    rw [Finset.mem_erase]
    refine ⟨?_, (mem_inversionSet_iff _ x y).mpr ⟨hdata.1, hinv⟩⟩
    intro heq
    have hx : x = w a.right := congrArg Prod.fst heq
    have hy : y = w a.left := congrArg Prod.snd heq
    rw [hx, hy] at hnew
    simp only [Equiv.symm_apply_apply, adjacentTransposition,
      Equiv.swap_apply_left, Equiv.swap_apply_right] at hnew
    exact a.left_lt_right.asymm hnew
  have hcard : (inversionSet (w.rightAdjacentSwap a).symm).card =
      ((inversionSet w.symm).erase (w a.right, w a.left)).card := by
    rw [Finset.card_erase_of_mem hroot]
    change length (w.rightAdjacentSwap a).symm = length w.symm - 1
    rw [length_symm, length_symm]
    have hdrop := length_rightAdjacentSwap_of_descent w a hdescent
    omega
  exact Finset.eq_of_subset_of_card_le hsub hcard.ge

/-- The positive-root positions obtained from the preceding permutation in a word. -/
def wordRootsFrom (w : FinPermutation n) : List (AdjacentPosition n) → List (Fin n × Fin n)
  | [] => []
  | a :: word => (w a.left, w a.right) :: wordRootsFrom (w.rightAdjacentSwap a) word

/-- Concatenating words continues root enumeration at the preceding word's permutation. -/
theorem wordRootsFrom_append (w : FinPermutation n) (u v : List (AdjacentPosition n)) :
    wordRootsFrom w (u ++ v) =
      wordRootsFrom w u ++ wordRootsFrom (applyRightAdjacentWord u w) v := by
  induction u generalizing w with
  | nil => rfl
  | cons a u ih =>
    simpa only [List.cons_append, wordRootsFrom, applyRightAdjacentWord_cons] using
      congrArg (List.cons (w a.left, w a.right)) (ih (w.rightAdjacentSwap a))

/-- An ascending adjacent step adds precisely its new inverse inversion. -/
theorem rightAdjacentSwap.inverse_inversions_ascent (w : FinPermutation n)
    (a : AdjacentPosition n) (hascent : w a.left < w a.right) :
    inversionSet (w.rightAdjacentSwap a).symm =
      insert (w a.left, w a.right) (inversionSet w.symm) := by
  classical
  have hd := swapped_hasDescent_of_ascent w a hascent
  have hupdate := rightAdjacentSwap.inverse_inversions_descent
    (w.rightAdjacentSwap a) a hd
  simp only [rightAdjacentSwap_involutive, rightAdjacentSwap_apply_left,
    rightAdjacentSwap_apply_right] at hupdate
  have hroot : (w a.left, w a.right) ∈ inversionSet (w.rightAdjacentSwap a).symm := by
    apply (mem_inversionSet_iff _ _ _).mpr
    refine ⟨hascent, ?_⟩
    simpa only [symm_rightAdjacentSwap_apply, Equiv.symm_apply_apply,
      adjacentTransposition, Equiv.swap_apply_left, Equiv.swap_apply_right] using a.left_lt_right
  rw [hupdate]
  exact (Finset.insert_erase hroot).symm

/-- Every reduced adjacent word enumerates the inverse inversions exactly once. -/
theorem wordRootsFrom_reduced_spec (word : List (AdjacentPosition n))
    (hred : (applyRightAdjacentWord word (Equiv.refl (Fin n))).length = word.length) :
    (wordRootsFrom (Equiv.refl (Fin n)) word).Nodup ∧
      (wordRootsFrom (Equiv.refl (Fin n)) word).toFinset =
        inversionSet (applyRightAdjacentWord word (Equiv.refl (Fin n))).symm := by
  classical
  induction word using List.reverseRecOn with
  | nil =>
    refine ⟨List.nodup_nil, ?_⟩
    symm
    change inversionSet (Equiv.refl (Fin n)) = ∅
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have h := (mem_inversionSet_iff (Equiv.refl (Fin n)) p.1 p.2).mp hp
    exact h.1.asymm h.2
  | append_singleton word a ih =>
    let w := applyRightAdjacentWord word (Equiv.refl (Fin n))
    have hres : applyRightAdjacentWord (word ++ [a]) (Equiv.refl (Fin n)) =
        w.rightAdjacentSwap a := by
      rw [applyRightAdjacentWord_append]
      rfl
    have hlen : (w.rightAdjacentSwap a).length = word.length + 1 := by
      simpa only [hres, List.length_append, List.length_singleton] using hred
    have hbound : w.length ≤ word.length := by
      have hb := length_result_le_length_add_word word (Equiv.refl (Fin n))
      simpa only [length_refl, zero_add] using hb
    have hascent : w a.left < w a.right := by
      rcases descent_or_ascent w a with hd | ha
      · have hdrop := length_rightAdjacentSwap_of_descent w a hd
        omega
      · exact ha
    have hrise := length_rightAdjacentSwap_of_ascent w a hascent
    have hprefix : (applyRightAdjacentWord word (Equiv.refl (Fin n))).length =
        word.length := by
      change w.length = word.length
      omega
    obtain ⟨hnodup, hset⟩ := ih hprefix
    change (wordRootsFrom (Equiv.refl (Fin n)) word).toFinset = inversionSet w.symm at hset
    have hnot : (w a.left, w a.right) ∉ wordRootsFrom (Equiv.refl (Fin n)) word := by
      rw [← List.mem_toFinset, hset]
      intro hp
      have h := (mem_inversionSet_iff w.symm _ _).mp hp
      simp only [Equiv.symm_apply_apply] at h
      exact a.left_lt_right.asymm h.2
    rw [wordRootsFrom_append, hres]
    change (wordRootsFrom (Equiv.refl (Fin n)) word ++ [(w a.left, w a.right)]).Nodup ∧ _
    refine ⟨hnodup.append (List.nodup_singleton _) (List.disjoint_singleton.mpr hnot), ?_⟩
    change (wordRootsFrom (Equiv.refl (Fin n)) word ++ [(w a.left, w a.right)]).toFinset =
      inversionSet (w.rightAdjacentSwap a).symm
    rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, hset,
      rightAdjacentSwap.inverse_inversions_ascent w a hascent]
    ext p
    simp only [Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false]
    exact or_comm

end Schubert.FinPermutation
