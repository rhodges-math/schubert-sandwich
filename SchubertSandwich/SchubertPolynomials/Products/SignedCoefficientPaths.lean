import SchubertSandwich.SchubertPolynomials.Divided.SignedPaths
import SchubertSandwich.SchubertPolynomials.Stability.Construction
import SchubertSandwich.FlagVarieties.TypeA.Permutations.CanonicalWords
import SchubertSandwich.FlagVarieties.TypeA.Permutations.BalancedWordLengths

/-! # Signed paths for a finite Schubert product coordinate

Two relative-longest words construct the two Schubert polynomials from the
staircase. A third word extracts the output coordinate. Each geometric-series
choice is recorded separately, so cancellation is the difference of two counts.
-/

namespace SchubertPolynomial

open Schubert.FinPermutation

/-- The canonical adjacent divided differences in their execution order. -/
def coefficientDDWord {n : ℕ} (w : Equiv.Perm (Fin n)) : List (AdjacentPosition n) :=
  ((canonicalReducedWord w).map adjacentPositionOfIndex).reverse

/-- The execution word has the inversion length of its permutation. -/
@[simp] theorem coefficientDDWord_length {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (coefficientDDWord w).length = length w := by
  simp only [coefficientDDWord, List.length_reverse, List.length_map,
    canonicalReducedWord_length]

/-- Reversing the execution order gives a reduced positive word for the finite permutation. -/
theorem coefficientDDWord_reduced {n : ℕ} (w : Equiv.Perm (Fin n)) :
    FinitaryPerm.IsReducedWord (FinitaryPerm.ofFinite n w)
      ((coefficientDDWord w).reverse.map FinitaryPerm.adjacentLetter) := by
  have hp := FinitaryPerm.ofFinite_wordProduct (coefficientDDWord w).reverse
  have hfinite : applyRightAdjacentWord (coefficientDDWord w).reverse
      (Equiv.refl (Fin n)) = w := by
    simp only [coefficientDDWord, List.reverse_reverse]
    exact canonicalReducedWord_product w
  rw [hfinite] at hp
  refine ⟨hp.symm, ?_⟩
  simp only [List.length_map, List.length_reverse, coefficientDDWord_length,
    FinitaryPerm.length_ofFinite, FinitaryPerm.finiteLength]

/-- One bounded branch word for each of the two constructions and the final extraction. -/
abbrev StructurePathChoices {n : ℕ} (u v w : Equiv.Perm (Fin n)) :=
  (Fin (coefficientDDWord (u⁻¹ * Fin.revPerm)).length → Fin (2 * n + 1)) ×
    (Fin (coefficientDDWord (v⁻¹ * Fin.revPerm)).length → Fin (2 * n + 1)) ×
      (Fin (coefficientDDWord w).length → Fin (2 * n + 1))

/-- Execute the two staircase paths, multiply their monomials, and extract the output path. -/
def structurePathResult {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (choices : StructurePathChoices u v w) : Option (Bool × (Fin n → ℕ)) := do
  let first ← runMonomialPath (coefficientDDWord (u⁻¹ * Fin.revPerm))
    (fun i => n - 1 - i.val) choices.1
  let second ← runMonomialPath (coefficientDDWord (v⁻¹ * Fin.revPerm))
    (fun i => n - 1 - i.val) choices.2.1
  let last ← runMonomialPath (coefficientDDWord w) (first.2 + second.2) choices.2.2
  pure (Bool.xor (Bool.xor first.1 second.1) last.1, last.2)

/-- Acceptance of a positive constant-term path. -/
def positiveStructurePath {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (choices : StructurePathChoices u v w) : Bool :=
  decide (structurePathResult u v w choices = some (false, 0))

/-- Acceptance of a negative constant-term path. -/
def negativeStructurePath {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (choices : StructurePathChoices u v w) : Bool :=
  decide (structurePathResult u v w choices = some (true, 0))

end SchubertPolynomial
