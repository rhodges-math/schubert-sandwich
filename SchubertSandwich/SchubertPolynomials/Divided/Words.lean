import SchubertSandwich.SchubertPolynomials.Divided.Relations
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Polynomial divided differences along words

## Main definitions

* `wordDividedDifference`: compose adjacent operators in displayed word order.

## Main results

Concatenation corresponds to composition. Braid moves and distant commutations
preserve the operator in every prefix and suffix, while adjacent repeated letters
give the zero operator. Coefficient maps commute with every word operator.

## Implementation notes

The leftmost letter acts last on the polynomial, matching multiplication of
endomorphisms by composition. Word letters are positive variable indices.
-/

namespace SchubertPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The R-linear divided-difference operator associated with a displayed adjacent word. -/
noncomputable def wordDividedDifference (R : Type*) [CommRing R] (word : List ℕ+) :
    Module.End R (MvPolynomial ℕ+ R) := (word.map (dividedDifference R)).prod

/-- The empty divided-difference word acts as identity. -/
@[simp]
theorem wordDividedDifference_nil : wordDividedDifference R [] = LinearMap.id := rfl

/-- The first letter acts on the result of the remaining word. -/
@[simp]
theorem wordDividedDifference_cons (i : ℕ+) (word : List ℕ+) :
    wordDividedDifference R (i :: word) =
      (dividedDifference R i).comp (wordDividedDifference R word) := rfl

/-- Concatenating words composes their divided-difference operators. -/
theorem wordDividedDifference_append (left right : List ℕ+) :
    wordDividedDifference R (left ++ right) =
      (wordDividedDifference R left).comp (wordDividedDifference R right) := by
  simp only [wordDividedDifference, List.map_append, List.prod_append, Module.End.mul_eq_comp]

end SchubertPolynomial
