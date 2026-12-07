import SchubertSandwich.Paper.PermutationInverseRead

/-! # Reading the relative permutation and its required support size -/

noncomputable section

namespace Sandwich

open Encodings Complexity Schubert.FinPermutation

/-- Read a relative entry by applying the target permutation and then the inverse of the first. -/
def pieriRelativeEntry (z : List Bool) (i : ℕ) : ℕ :=
  inverseEntry 0 z (boundedTripleEntry (inputDimension z) 2 i z)

/-- The relative entries are polynomial-time unary lookups. -/
theorem pieriRelativeEntry_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) : UnaryFn (fun z => pieriRelativeEntry (Z z) (I z)) :=
  inverseEntry_unary 0 hZ
    (boundedTripleEntry_unary hZ (inputDimension_unary hZ) (UnaryFn.const 2) hI)

/-- On a validated triple the lookup agrees with the finite relative permutation. -/
theorem pieriRelativeEntry_eq (z : List Bool) (h : ValidPermutationTriple z)
    (i : Fin (inputDimension z)) :
    pieriRelativeEntry z i.val = (((inputPermutation 0 z h)⁻¹ * inputPermutation 2 z h) i).val := by
  let p := inputPermutation 2 z h
  have hp : (p i).val = boundedTripleEntry (inputDimension z) 2 i.val z :=
    parsedPermutation_apply _ _ _ (validPermutationTriple_list z h 2) i
  simpa only [pieriRelativeEntry, ← hp, Equiv.Perm.mul_apply] using inverseEntry_eq 0 z h (p i)

/-- The required cycle support size is the target length minus the input length, plus one. -/
def pieriExpectedSupport (z : List Bool) : ℕ :=
  boundedTripleInversionCount false (inputDimension z) 2 z -
    boundedTripleInversionCount false (inputDimension z) 0 z + 1

/-- Both inversion counts and their support-size combination are unary polynomial time. -/
theorem pieriExpectedSupport_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun z => pieriExpectedSupport (Z z)) := by
  have hn := inputDimension_unary hZ
  have hfirst := boundedTripleInversionCount_unary false hZ hn (UnaryFn.const 0)
  have hlast := boundedTripleInversionCount_unary false hZ hn (UnaryFn.const 2)
  exact (hlast.sub hfirst).add (UnaryFn.const 1)

/-- The total support-size computation recovers the prescribed inversion difference. -/
theorem pieriExpectedSupport_eq (z : List Bool) (h : ValidPermutationTriple z) :
    pieriExpectedSupport z =
      length (inputPermutation 2 z h) - length (inputPermutation 0 z h) + 1 := by
  unfold pieriExpectedSupport
  have hlast : boundedTripleInversionCount false (inputDimension z) 2 z =
      length (inputPermutation 2 z h) := boundedInversions_eq_wordLength false _ 2 z
        (validPermutationTriple_list z h 2)
  have hfirst : boundedTripleInversionCount false (inputDimension z) 0 z =
      length (inputPermutation 0 z h) := boundedInversions_eq_wordLength false _ 0 z
        (validPermutationTriple_list z h 0)
  rw [hlast, hfirst]

end Sandwich
