import SchubertSandwich.Paper.InputWordData
import SchubertSandwich.CompactIncidence.SourceCoordinates

/-!
# Matching parsed metadata with the canonical incidence data

All three words are the existing canonical Schubert words of the parsed permutations.
Their computed lengths and labels determine the same occurrence and source dimensions.
-/

noncomputable section

namespace Sandwich

open Encodings Schubert.FinPermutation CompactIncidence

/-- Canonical incidence words of the three validated input permutations. -/
def inputWords (z : List Bool) (h : ValidPermutationTriple z) :
    IncidenceWords (inputDimension z) :=
  schubertWords (inputPermutation 0 z h) (inputPermutation 1 z h) (inputPermutation 2 z h)

/-- The computed first-word length agrees with the canonical incidence word. -/
theorem inputWords_first_length (z : List Bool) (h : ValidPermutationTriple z) :
    (inputWords z h).first.length = inputWordLength 0 z := by
  calc
    _ = length ((inputPermutation 0 z h).trans Fin.revPerm) := canonicalReducedWord_length _
    _ = length (inputWordPermutation 0 z h) :=
      (congrArg length (inputWordPermutation_first z h)).symm
    _ = _ := (inputWordLength_eq 0 z h).symm

/-- The computed second-word length agrees with the canonical incidence word. -/
theorem inputWords_second_length (z : List Bool) (h : ValidPermutationTriple z) :
    (inputWords z h).second.length = inputWordLength 1 z := by
  calc
    _ = length ((inputPermutation 1 z h).trans Fin.revPerm) := canonicalReducedWord_length _
    _ = length (inputWordPermutation 1 z h) :=
      (congrArg length (inputWordPermutation_second z h)).symm
    _ = _ := (inputWordLength_eq 1 z h).symm

/-- The computed third-word length agrees with the canonical incidence word. -/
theorem inputWords_third_length (z : List Bool) (h : ValidPermutationTriple z) :
    (inputWords z h).third.length = inputWordLength 2 z := by
  calc
    _ = length (inputPermutation 2 z h) := canonicalReducedWord_length _
    _ = length (inputWordPermutation 2 z h) :=
      (congrArg length (inputWordPermutation_third z h)).symm
    _ = _ := (inputWordLength_eq 2 z h).symm

/-- Every first-word query is an entry of the canonical incidence word. -/
theorem inputWords_first_label (z : List Bool) (h : ValidPermutationTriple z) (q : ℕ)
    (hq : q < inputWordLength 0 z) :
    inputWordLabel 0 q z = ((inputWords z h).first.map Fin.val).getD q 0 := by
  exact (inputWordLabel_eq 0 q z h hq).trans
    (congrArg (fun σ : Equiv.Perm (Fin (inputDimension z)) =>
      ((canonicalReducedWord σ).map Fin.val).getD q 0) (inputWordPermutation_first z h))

/-- Every second-word query is an entry of the canonical incidence word. -/
theorem inputWords_second_label (z : List Bool) (h : ValidPermutationTriple z) (q : ℕ)
    (hq : q < inputWordLength 1 z) :
    inputWordLabel 1 q z = ((inputWords z h).second.map Fin.val).getD q 0 := by
  exact (inputWordLabel_eq 1 q z h hq).trans
    (congrArg (fun σ : Equiv.Perm (Fin (inputDimension z)) =>
      ((canonicalReducedWord σ).map Fin.val).getD q 0) (inputWordPermutation_second z h))

/-- Every third-word query is an entry of the canonical incidence word. -/
theorem inputWords_third_label (z : List Bool) (h : ValidPermutationTriple z) (q : ℕ)
    (hq : q < inputWordLength 2 z) :
    inputWordLabel 2 q z = ((inputWords z h).third.map Fin.val).getD q 0 := by
  exact (inputWordLabel_eq 2 q z h hq).trans
    (congrArg (fun σ : Equiv.Perm (Fin (inputDimension z)) =>
      ((canonicalReducedWord σ).map Fin.val).getD q 0) (inputWordPermutation_third z h))

/-- The total computed occurrence count equals the canonical incidence size. -/
theorem inputOccurrenceCount_eq_size (z : List Bool) (h : ValidPermutationTriple z) :
    inputOccurrenceCount z = (inputWords z h).size := by
  exact congrArg₂ Nat.add (inputWords_first_length z h).symm
    (congrArg₂ Nat.add (inputWords_second_length z h).symm (inputWords_third_length z h).symm)

/-- A balanced validated input has the prescribed number of rotation occurrences. -/
theorem inputOccurrenceCount_eq_balanced (z : List Bool) (h : ValidPermutationTriple z)
    (hbalanced : inputIsBalanced z) :
    inputOccurrenceCount z = inputDimension z * (inputDimension z - 1) :=
  (inputOccurrenceCount_eq_size z h).trans
    (schubertWords_size (inputPermutation 0 z h) (inputPermutation 1 z h)
      (inputPermutation 2 z h) ((inputIsBalanced_iff z h).1 hbalanced))

/-- A balanced parsed source has the same `2n²` coordinates as the canonical source. -/
theorem inputWords_dimension (z : List Bool) (h : ValidPermutationTriple z)
    (hbalanced : inputIsBalanced z) :
    (inputWords z h).dimension = 2 * (inputDimension z * inputDimension z) :=
  schubertWords_dimension (inputPermutation 0 z h) (inputPermutation 1 z h)
    (inputPermutation 2 z h) ((inputIsBalanced_iff z h).1 hbalanced)

end Sandwich
