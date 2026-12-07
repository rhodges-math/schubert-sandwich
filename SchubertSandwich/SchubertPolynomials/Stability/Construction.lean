import SchubertSandwich.SchubertPolynomials.Divided.Multiplication
import SchubertSandwich.SchubertPolynomials.Stability.Staircase
import SchubertSandwich.Permutations.Finitary.Relative

/-! # The divided-difference construction of Schubert polynomials

## Main definitions

* `ambientSchubert`: apply the inverse-relative longest operator to the staircase.
* `schubert`: use the least positive support bound as the ambient size.

## Main results

The defining formula agrees with every reduced expression for its operator.
Coefficient homomorphisms preserve these polynomials. The identity polynomial is
one, and the ambient longest polynomial is the staircase monomial.

## Implementation notes

The permutation and variable carriers are positive-indexed. Polynomial operators
compose in displayed reduced-word order. Coefficient rings are arbitrary CommRing.

## References

L. Manivel, *Symmetric functions, Schubert polynomials and degeneracy loci*, Sections 2.3--2.5.
-/

namespace SchubertPolynomial

/-- The ambient divided-difference formula for the Schubert polynomial. -/
noncomputable def ambientSchubert (R : Type*) [CommRing R] (n : ℕ)
    (w : FinitaryPerm ℕ+) : MvPolynomial ℕ+ R :=
  permutationDividedDifference R (w⁻¹ * FinitaryPerm.longestElement n) (staircaseMonomial R n)

/-- The Schubert polynomial constructed at the permutation's least positive support bound. -/
noncomputable def schubert (R : Type*) [CommRing R] (w : FinitaryPerm ℕ+) :
    MvPolynomial ℕ+ R := ambientSchubert R w.forwardStability w

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Every reduced relative expression evaluates the ambient Schubert formula. -/
theorem ambientSchubert_eq_word (n : ℕ) (w : FinitaryPerm ℕ+) (word : List ℕ+)
    (hword : FinitaryPerm.IsReducedWord (w⁻¹ * FinitaryPerm.longestElement n) word) :
    ambientSchubert R n w = wordDividedDifference R word (staircaseMonomial R n) := by
  rw [ambientSchubert, permutationDividedDifference_eq word hword]

/-- Identity has ambient polynomial one at size zero. -/
theorem ambientSchubert_zero : ambientSchubert R 0 (1 : FinitaryPerm ℕ+) = 1 := by
  rw [ambientSchubert, inv_one, one_mul, FinitaryPerm.longestElement_zero,
    permutationDividedDifference_one, LinearMap.id_apply, staircaseMonomial_zero]

/-- The identity Schubert polynomial is one. -/
@[simp]
theorem schubert_one : schubert R (1 : FinitaryPerm ℕ+) = 1 := by
  rw [schubert, FinitaryPerm.forwardStability_one, ambientSchubert, inv_one, one_mul,
    FinitaryPerm.longestElement_one, permutationDividedDifference_one,
    LinearMap.id_apply, staircaseMonomial_one]

end SchubertPolynomial
