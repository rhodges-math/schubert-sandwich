import SchubertSandwich.Encodings.BoundedSortingQuery
import SchubertSandwich.FlagVarieties.TypeA.Permutations.CanonicalWords

/-!
# Matching bounded sorting metadata with the canonical words

The neutral bounded-vector algorithm removes the same least right descents as the canonical
permutation producer. Its reverse-order queries therefore need no additional word input.
-/

noncomputable section

namespace Sandwich

open Encodings Schubert.FinPermutation

/-- Forward values of a finite permutation, extended by zero outside its finite domain. -/
def permutationVector {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : ℕ) : ℕ :=
  if hj : j < n then (σ ⟨j, hj⟩).val else 0

/-- A finite coordinate of the vector is the corresponding permutation value. -/
theorem permutationVector_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permutationVector σ i.val = (σ i).val := by
  rw [permutationVector, dite_eq_left i.isLt]

/-- The neutral inversion count agrees with the carried Coxeter-length producer. -/
theorem naturalInversionCount_permutationVector {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    naturalInversionCount n (permutationVector σ) = length σ := by
  rw [naturalInversionCount_eq_card]
  unfold length inversionSet
  congr 1
  apply Finset.filter_congr
  intro p _
  rw [permutationVector_apply, permutationVector_apply]
  rfl

/-- The neutral least adjacent descent equals the prescribed least right-descent label. -/
theorem leastAdjacentDescent_permutationVector {n : ℕ} (σ : Equiv.Perm (Fin n))
    (h : (rightDescentIndices σ).Nonempty) :
    leastAdjacentDescent n (permutationVector σ) = (leastRightDescent σ h).val := by
  let i := leastRightDescent σ h
  have himem : i ∈ rightDescentIndices σ := Finset.min'_mem _ h
  have hidec : σ (adjacentPositionOfIndex i).right < σ (adjacentPositionOfIndex i).left :=
    (Finset.mem_filter.mp himem).2
  have hinat : permutationVector σ (i.val + 1) < permutationVector σ i.val := by
    change permutationVector σ (adjacentPositionOfIndex i).right.val <
      permutationVector σ (adjacentPositionOfIndex i).left.val
    rw [permutationVector_apply, permutationVector_apply]
    exact hidec
  have hle : leastAdjacentDescent n (permutationVector σ) ≤ i.val := by
    by_contra hn
    exact (leastAdjacentDescent_min n (permutationVector σ) (by omega)) hinat
  have hjlt : leastAdjacentDescent n (permutationVector σ) < n - 1 := hle.trans_lt i.isLt
  let j : Fin (n - 1) := ⟨leastAdjacentDescent n (permutationVector σ), hjlt⟩
  have hjdec : σ (adjacentPositionOfIndex j).right < σ (adjacentPositionOfIndex j).left := by
    have hs := leastAdjacentDescent_spec n (permutationVector σ) hjlt
    change permutationVector σ (adjacentPositionOfIndex j).right.val <
      permutationVector σ (adjacentPositionOfIndex j).left.val at hs
    rw [permutationVector_apply, permutationVector_apply] at hs
    exact hs
  have hjmem : j ∈ rightDescentIndices σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjdec⟩
  have hge := leastRightDescent_le σ h j hjmem
  exact le_antisymm hle hge

/-- One neutral sorting step is the canonical right adjacent swap of the permutation. -/
theorem adjacentSortingStep_permutationVector {n : ℕ} (σ : Equiv.Perm (Fin n))
    (h : (rightDescentIndices σ).Nonempty) :
    adjacentSortingStep n (permutationVector σ) =
      permutationVector
        (rightAdjacentSwap σ (adjacentPositionOfIndex (leastRightDescent σ h))) := by
  let i := leastRightDescent σ h
  funext j
  unfold adjacentSortingStep
  rw [leastAdjacentDescent_permutationVector σ h]
  change permutationVector σ (adjacentSourceIndex n i.val j) =
    permutationVector (rightAdjacentSwap σ (adjacentPositionOfIndex i)) j
  unfold adjacentSourceIndex
  rw [ite_eq_left i.isLt]
  by_cases hj0 : j = i.val
  · rw [ite_eq_left hj0]
    subst j
    change permutationVector σ (adjacentPositionOfIndex i).right.val =
      permutationVector (rightAdjacentSwap σ (adjacentPositionOfIndex i))
        (adjacentPositionOfIndex i).left.val
    rw [permutationVector_apply, permutationVector_apply, rightAdjacentSwap_apply_left]
  · rw [ite_eq_right hj0]
    by_cases hj1 : j = i.val + 1
    · rw [ite_eq_left hj1]
      subst j
      change permutationVector σ (adjacentPositionOfIndex i).left.val =
        permutationVector (rightAdjacentSwap σ (adjacentPositionOfIndex i))
          (adjacentPositionOfIndex i).right.val
      rw [permutationVector_apply, permutationVector_apply, rightAdjacentSwap_apply_right]
    · rw [ite_eq_right hj1]
      by_cases hj : j < n
      · let k : Fin n := ⟨j, hj⟩
        have hk0 : k ≠ (adjacentPositionOfIndex i).left := fun he => hj0 (congrArg Fin.val he)
        have hk1 : k ≠ (adjacentPositionOfIndex i).right := fun he => hj1 (congrArg Fin.val he)
        change permutationVector σ k.val =
          permutationVector (rightAdjacentSwap σ (adjacentPositionOfIndex i)) k.val
        rw [permutationVector_apply, permutationVector_apply,
          rightAdjacentSwap_apply_of_ne σ (adjacentPositionOfIndex i) k hk0 hk1]
      · simp only [permutationVector, dite_eq_right hj]

/-- Iterated neutral sorting reads exactly the canonical least-descent removal sequence. -/
theorem canonicalSortingWord_query {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : k < length σ) :
    leastAdjacentDescent n (adjacentSortingIter n (permutationVector σ) k) =
      ((canonicalSortingWord σ).map Fin.val).getD k 0 := by
  by_cases h : (rightDescentIndices σ).Nonempty
  · have _hdrop := length_rightAdjacentSwap_of_descent σ
      (adjacentPositionOfIndex (leastRightDescent σ h)) (hasDescent_leastRightDescent σ h)
    rw [canonicalSortingWord_cons σ h, List.map_cons]
    cases k with
    | zero =>
      rw [List.getD_cons_zero]
      exact leastAdjacentDescent_permutationVector σ h
    | succ k =>
      rw [List.getD_cons_succ, adjacentSortingIter_succ_left,
        adjacentSortingStep_permutationVector σ h]
      exact canonicalSortingWord_query
        (rightAdjacentSwap σ (adjacentPositionOfIndex (leastRightDescent σ h))) k (by omega)
  · have hnil := canonicalSortingWord_nil σ h
    have hlength := (canonicalSortingWord_spec σ).2
    rw [hnil, List.length_nil] at hlength
    omega
termination_by length σ
decreasing_by
  have _hdrop := length_rightAdjacentSwap_of_descent σ
    (adjacentPositionOfIndex (leastRightDescent σ h)) (hasDescent_leastRightDescent σ h)
  omega

/-- Reverse sorting queries recover the sole canonical reduced-word producer entry by entry. -/
theorem canonicalReducedWord_query {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : ℕ) (hq : q < length σ) :
    adjacentSortingQuery n (permutationVector σ) (length σ) q =
      ((canonicalReducedWord σ).map Fin.val).getD q 0 := by
  have hlength : ((canonicalSortingWord σ).map Fin.val).length = length σ := by
    rw [List.length_map, (canonicalSortingWord_spec σ).2]
  unfold adjacentSortingQuery
  rw [canonicalReducedWord, List.map_reverse, List.getD_reverse q (by omega), hlength]
  exact canonicalSortingWord_query σ (length σ - 1 - q) (by omega)

/-- Sorting by the leftmost adjacent inversion and reversing the swaps gives a reduced word. -/
theorem reducedExpressions_spec {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∀ h : (rightDescentIndices σ).Nonempty,
      let i := leastRightDescent σ h
      let swap := adjacentPositionOfIndex i
      leastAdjacentDescent n (permutationVector σ) = i.val ∧
        canonicalSortingWord σ = i :: canonicalSortingWord (rightAdjacentSwap σ swap) ∧
        length (rightAdjacentSwap σ swap) + 1 = length σ) ∧
    applyRightAdjacentWord ((canonicalSortingWord σ).map adjacentPositionOfIndex) σ =
      Equiv.refl (Fin n) ∧
    canonicalReducedWord σ = (canonicalSortingWord σ).reverse ∧
    applyRightAdjacentWord ((canonicalReducedWord σ).map adjacentPositionOfIndex)
      (Equiv.refl (Fin n)) = σ ∧
    (canonicalReducedWord σ).length = length σ := by
  refine ⟨?_, (canonicalSortingWord_spec σ).1, rfl, canonicalReducedWord_product σ,
    canonicalReducedWord_length σ⟩
  intro h
  exact ⟨leastAdjacentDescent_permutationVector σ h, canonicalSortingWord_cons σ h,
    length_rightAdjacentSwap_of_descent σ _ (hasDescent_leastRightDescent σ h)⟩

end Sandwich
