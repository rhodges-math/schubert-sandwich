import SchubertSandwich.Paper.FactorStreamMetadata
import SchubertSandwich.CompactIncidence.SchubertData

/-!
# Canonical typed data of the validated permutation input

The total polynomial-time parser determines the three finite permutations, their prescribed
word lengths and labels, and the degree-compatibility condition.
-/

noncomputable section

namespace Sandwich

open Encodings Complexity LinearProgramming Schubert.FinPermutation CompactIncidence

/-- Each list of a validated triple satisfies the bounded permutation conditions. -/
theorem validPermutationTriple_list (z : List Bool) (h : ValidPermutationTriple z) (word : Fin 3) :
    BoundedPermutationList (inputDimension z) word.val z := by
  fin_cases word
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

/-- One of the three finite input permutations recovered from its validated natural list. -/
def inputPermutation (word : Fin 3) (z : List Bool) (h : ValidPermutationTriple z) :
    Equiv.Perm (Fin (inputDimension z)) :=
  parsedPermutation (inputDimension z) word.val z (validPermutationTriple_list z h word)

/-- The permutation whose canonical word labels the selected occurrence block. -/
def inputWordPermutation (word : Fin 3) (z : List Bool) (h : ValidPermutationTriple z) :
    Equiv.Perm (Fin (inputDimension z)) :=
  parsedWordPermutation (decide (word.val < 2)) (inputDimension z) word.val z
    (validPermutationTriple_list z h word)

/-- Computed word lengths agree with the canonical finite permutation lengths. -/
theorem inputWordLength_eq (word : Fin 3) (z : List Bool) (h : ValidPermutationTriple z) :
    inputWordLength word z = length (inputWordPermutation word z h) :=
  boundedInversions_eq_wordLength _ _ _ z (validPermutationTriple_list z h word)

/-- Every computed valid word label is read from the prescribed canonical reduced word. -/
theorem inputWordLabel_eq (word : Fin 3) (q : ℕ) (z : List Bool) (h : ValidPermutationTriple z)
    (hq : q < inputWordLength word z) :
    inputWordLabel word q z =
      ((canonicalReducedWord (inputWordPermutation word z h)).map Fin.val).getD q 0 := by
  apply sortingQuery_eq_reducedWord _ _ _ _ z
    (validPermutationTriple_list z h word)
  change q < length (inputWordPermutation word z h)
  rwa [← inputWordLength_eq word z h]

/-- A valid computed block label lies in the adjacent-position range. -/
theorem inputWordLabel_lt (word : Fin 3) (q : ℕ) (z : List Bool) (h : ValidPermutationTriple z)
    (hq : q < inputWordLength word z) : inputWordLabel word q z < inputDimension z - 1 := by
  rw [inputWordLabel_eq word q z h hq]
  have hqword : q < (canonicalReducedWord (inputWordPermutation word z h)).length := by
    rw [canonicalReducedWord_length, ← inputWordLength_eq word z h]
    exact hq
  have hqmap : q < ((canonicalReducedWord (inputWordPermutation word z h)).map Fin.val).length :=
    by simpa only [List.length_map] using hqword
  rw [List.getD_eq_getElem ((canonicalReducedWord (inputWordPermutation word z h)).map Fin.val)
    0 hqmap]
  rw [List.getElem_map]
  exact ((canonicalReducedWord (inputWordPermutation word z h))[q]'hqword).isLt

/-- The first word permutation is the reversed image of the first input permutation. -/
theorem inputWordPermutation_first (z : List Bool) (h : ValidPermutationTriple z) :
    inputWordPermutation 0 z h = (inputPermutation 0 z h).trans Fin.revPerm := rfl

/-- The second word permutation is the reversed image of the second input permutation. -/
theorem inputWordPermutation_second (z : List Bool) (h : ValidPermutationTriple z) :
    inputWordPermutation 1 z h = (inputPermutation 1 z h).trans Fin.revPerm := rfl

/-- The third word uses the third input permutation directly. -/
theorem inputWordPermutation_third (z : List Bool) (h : ValidPermutationTriple z) :
    inputWordPermutation 2 z h = inputPermutation 2 z h := rfl

/-- Degree compatibility computed on the original input permutations. -/
def inputIsBalanced (z : List Bool) : Prop :=
  boundedTripleInversionCount false (inputDimension z) 2 z =
    boundedTripleInversionCount false (inputDimension z) 0 z +
      boundedTripleInversionCount false (inputDimension z) 1 z

/-- The degree-compatibility check is polynomial-time. -/
theorem inputIsBalanced_fpPred : FPPred inputIsBalanced := by
  have hn := inputDimension_unary id_mem_FP
  exact FPPred.eq (boundedTripleInversionCount_unary false id_mem_FP hn (UnaryFn.const 2))
    ((boundedTripleInversionCount_unary false id_mem_FP hn (UnaryFn.const 0)).add
      (boundedTripleInversionCount_unary false id_mem_FP hn (UnaryFn.const 1)))

/-- The computed degree check is exactly the carried finite-permutation degree condition. -/
theorem inputIsBalanced_iff (z : List Bool) (h : ValidPermutationTriple z) :
    inputIsBalanced z ↔ length (inputPermutation 2 z h) =
      length (inputPermutation 0 z h) + length (inputPermutation 1 z h) := by
  unfold inputIsBalanced
  rw [boundedInversions_eq_wordLength false _ 2 z (validPermutationTriple_list z h 2),
    boundedInversions_eq_wordLength false _ 0 z (validPermutationTriple_list z h 0),
    boundedInversions_eq_wordLength false _ 1 z (validPermutationTriple_list z h 1)]
  rfl

section FrameRow

attribute [local irreducible] inputDimension inputWordLength inputWordLabel

/-- The natural forward lookup is exactly the sole incidence frame's reversed permutation row. -/
theorem inputRhoRow_eq_rev (z : List Bool) (h : ValidPermutationTriple z)
    (i : Fin (inputDimension z)) :
    inputRhoRow z i.val = (Fin.revPerm (inputPermutation 0 z h i)).val := by
  have hv := parsedPermutation_apply (inputDimension z) 0 z
    (validPermutationTriple_list z h 0) i
  change (inputPermutation 0 z h i).val =
    boundedTripleEntry (inputDimension z) 0 i.val z at hv
  change inputDimension z - 1 - boundedTripleEntry (inputDimension z) 0 i.val z =
    inputDimension z - ((inputPermutation 0 z h i).val + 1)
  rw [hv, Nat.sub_sub, Nat.add_comm 1]

end FrameRow

end Sandwich
