import SchubertSandwich.FlagVarieties.TypeA.Permutations.CanonicalWords
import SchubertSandwich.FlagVarieties.TypeA.Permutations.BruhatGraded

/-!
# Bruhat subwords of every reduced adjacent word

Reverse-word induction removes the final descent of the upper endpoint.
The adjacent lifting property either removes the same descent below or skips
that letter. Thus every lower Bruhat permutation has a reduced subword in any
chosen reduced expression, not only the canonical least-descent expression.
-/

namespace Schubert.FinPermutation

variable {n : ℕ}

/-- Every lower Bruhat permutation is represented by a reduced subword of a given reduced word. -/
theorem exists_reduced_adjacent_subword (A : List (AdjacentPosition n))
    (hred : (applyRightAdjacentWord A (Equiv.refl (Fin n))).length = A.length)
    {u : FinPermutation n} (huv : u ≤ᴮ applyRightAdjacentWord A (Equiv.refl (Fin n))) :
    ∃ L : List (AdjacentPosition n), L.Sublist A ∧
      applyRightAdjacentWord L (Equiv.refl (Fin n)) = u ∧ L.length = u.length := by
  induction A using List.reverseRecOn generalizing u with
  | nil =>
    have hurefl := strongBruhat_antisymm huv (refl_strongBruhatLE u)
    subst u
    exact ⟨[], List.Sublist.refl [], rfl, (length_refl n).symm⟩
  | append_singleton A a ih =>
    let v := applyRightAdjacentWord A (Equiv.refl (Fin n))
    have hprefix := reduced_append_prefix_and_ascent A a hred
    have hdesv : (v.rightAdjacentSwap a).HasDescent a.left :=
      swapped_hasDescent_of_ascent v a hprefix.2
    have hupper : u ≤ᴮ v.rightAdjacentSwap a := by
      simpa only [applyRightAdjacentWord_append, applyRightAdjacentWord_cons,
        applyRightAdjacentWord_nil] using huv
    rcases descent_or_ascent u a with hdesu | hascu
    · have hbelow := rightAdjacentSwap.strongBruhatLE_both_descent a hupper hdesu hdesv
      simp only [rightAdjacentSwap_involutive] at hbelow
      obtain ⟨L, hsub, hprod, hlen⟩ := ih (u := u.rightAdjacentSwap a) hprefix.1 hbelow
      refine ⟨L ++ [a], hsub.append (List.Sublist.refl [a]), ?_, ?_⟩
      · simp only [applyRightAdjacentWord_append, applyRightAdjacentWord_cons,
          applyRightAdjacentWord_nil, hprod, rightAdjacentSwap_involutive]
      · have hdropu := length_rightAdjacentSwap_of_descent u a hdesu
        simpa only [List.length_append, List.length_singleton, hlen] using hdropu
    · have hbelow := rightAdjacentSwap.strongBruhatLE_ascent_descent a hupper hascu hdesv
      simp only [rightAdjacentSwap_involutive] at hbelow
      obtain ⟨L, hsub, hprod, hlen⟩ := ih (u := u) hprefix.1 hbelow
      exact ⟨L, hsub.trans (List.sublist_append_left _ _), hprod, hlen⟩

/-- Every reduced word contains the Bruhat-lower products as reduced finite-label subwords. -/
theorem exists_reduced_label_subword (A : List (Fin (n - 1)))
    (hred : (applyRightAdjacentWord (A.map adjacentPositionOfIndex)
      (Equiv.refl (Fin n))).length = A.length)
    {u : FinPermutation n}
    (huv : u ≤ᴮ applyRightAdjacentWord (A.map adjacentPositionOfIndex) (Equiv.refl (Fin n))) :
    ∃ L : List (Fin (n - 1)), L.Sublist A ∧
      applyRightAdjacentWord (L.map adjacentPositionOfIndex) (Equiv.refl (Fin n)) = u ∧
      L.length = u.length := by
  obtain ⟨L, hsub, hprod, hlen⟩ := exists_reduced_adjacent_subword
    (A.map adjacentPositionOfIndex) (by simpa only [List.length_map] using hred) huv
  refine ⟨L.map adjacentIndex, ?_, ?_, ?_⟩
  · simpa [List.map_map, Function.comp_def] using hsub.map adjacentIndex
  · simpa [List.map_map, Function.comp_def] using hprod
  · simpa only [List.length_map] using hlen

end Schubert.FinPermutation
