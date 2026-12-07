import SchubertSandwich.Paper.CanonicalWordEvaluation

/-!
# Canonical words derived from validated input lists

The first two word permutations reverse the values of the input permutation. The third uses
the input values directly. All lengths and word labels are provided by the neutral FP parser.
-/

noncomputable section

namespace Sandwich

open Encodings Schubert.FinPermutation

/-- The permutation whose canonical word is read from one validated input list. -/
def parsedWordPermutation (reverse : Bool) (n listIndex : ℕ) (z : List Bool)
    (h : BoundedPermutationList n listIndex z) : Equiv.Perm (Fin n) :=
  if reverse then (parsedPermutation n listIndex z h).trans Fin.revPerm
  else parsedPermutation n listIndex z h

/-- Parsed ordinary and reverse values agree with the corresponding finite word permutation. -/
theorem boundedVectorEntry_parsedWordPermutation (reverse : Bool) (n listIndex : ℕ)
    (z : List Bool) (h : BoundedPermutationList n listIndex z) (i : Fin n) :
    boundedVectorEntry reverse n listIndex i.val z =
      (parsedWordPermutation reverse n listIndex z h i).val := by
  have hv := parsedPermutation_apply n listIndex z h i
  cases reverse
  · exact hv.symm
  · change n - 1 - boundedTripleEntry n listIndex i.val z =
      n - ((parsedPermutation n listIndex z h i).val + 1)
    rw [hv]
    omega

/-- The computed inversion count is the length of the prescribed canonical word permutation. -/
theorem boundedInversions_eq_wordLength (reverse : Bool) (n listIndex : ℕ)
    (z : List Bool) (h : BoundedPermutationList n listIndex z) :
    boundedTripleInversionCount reverse n listIndex z =
      length (parsedWordPermutation reverse n listIndex z h) := by
  unfold boundedTripleInversionCount
  rw [naturalInversionCount_eq_card]
  unfold length inversionSet
  congr 1
  apply Finset.filter_congr
  intro p _
  rw [boundedVectorEntry_parsedWordPermutation reverse n listIndex z h p.2,
    boundedVectorEntry_parsedWordPermutation reverse n listIndex z h p.1]
  rfl

/-- Every valid queried label is the corresponding entry of the sole canonical word producer. -/
theorem sortingQuery_eq_reducedWord (reverse : Bool) (n listIndex q : ℕ)
    (z : List Bool) (h : BoundedPermutationList n listIndex z)
    (hq : q < length (parsedWordPermutation reverse n listIndex z h)) :
    boundedSortingQuery reverse n listIndex q z =
      ((canonicalReducedWord (parsedWordPermutation reverse n listIndex z h)).map Fin.val).getD
        q 0 := by
  have hprefix : ∀ j < n, boundedVectorEntry reverse n listIndex j z =
      permutationVector (parsedWordPermutation reverse n listIndex z h) j := by
    intro j hj
    exact (boundedVectorEntry_parsedWordPermutation reverse n listIndex z h ⟨j, hj⟩).trans
      (permutationVector_apply (parsedWordPermutation reverse n listIndex z h) ⟨j, hj⟩).symm
  unfold boundedSortingQuery
  rw [boundedInversions_eq_wordLength reverse n listIndex z h,
    adjacentSortingQuery_congr hprefix]
  exact canonicalReducedWord_query _ q hq

end Sandwich
