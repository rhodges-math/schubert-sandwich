import SchubertSandwich.Encodings.PermutationCode
import SchubertSandwich.Paper.InputWordData
import SchubertSandwich.SchubertIntersections.Coefficient

/-! # Schubert counting on the prescribed binary input -/

noncomputable section

namespace Sandwich

open Encodings SchubertIntersections

/-- The coefficient of an internal permutation triple, with zero on invalid codes. -/
def decodedCoefficient (z : List Bool) : ℕ := by
  classical
  exact if h : ValidPermutationTriple z then
    schubertCoefficient (inputPermutation 0 z h) (inputPermutation 1 z h)
      (inputPermutation 2 z h)
    else 0

/-- Schubert counts the decoded coefficient of a rank-prefixed permutation triple.
Malformed strings have value zero. -/
def schubert (code : List Bool) : ℕ := decodedCoefficient (paperTripleToInternal code)

/-- The rank of a translated valid code is its declared positive rank. -/
theorem inputDimension_translation {code : List Bool} (hv : PaperTripleValid code) :
    inputDimension (paperTripleToInternal code) = paperRank code := by
  unfold inputDimension
  rw [paperTripleToInternal_of_valid hv, paperTripleCandidate,
    tripleListLength_encodeTriple _ _ _ (by decide : 0 < 3)]
  simp only [listOf_zero, paperList, List.length_map, List.length_range]

/-- Valid external codes count their decoded permutation triples. -/
theorem schubert_of_translated {code : List Bool}
    (h : ValidPermutationTriple (paperTripleToInternal code)) :
    schubert code =
      schubertCoefficient (inputPermutation 0 (paperTripleToInternal code) h)
        (inputPermutation 1 (paperTripleToInternal code) h)
        (inputPermutation 2 (paperTripleToInternal code) h) := by
  unfold schubert decodedCoefficient
  exact dite_eq_left h

/-- A malformed external code has Schubert value zero. -/
theorem schubert_of_invalid {code : List Bool} (h : ¬ PaperTripleValid code) :
    schubert code = 0 := by
  unfold schubert decodedCoefficient
  apply dite_eq_right
  rw [paperTripleToInternal_of_invalid h]
  exact not_validPermutationTriple_nil

end Sandwich
