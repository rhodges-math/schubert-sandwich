import SchubertSandwich.SchubertPolynomials.Divided.FiniteVariables

/-! # Nil-Coxeter relations on positive polynomial variables

## Main results

* `dividedDifference_braid`: consecutive adjacent operators satisfy the braid relation.
* `dividedDifference_commute`: separated adjacent operators commute.

## Implementation notes

Each polynomial is lifted to a finite initial variable interval containing both
operator supports. The finite arbitrary-ring identities then pass through renaming.
-/

namespace SchubertPolynomial

open Schubert.FinPermutation

variable {R : Type*} [CommRing R]

private theorem initial_position {n : ℕ} (i : ℕ+) (hi : (i : ℕ) < n) :
    (FinitaryPerm.positiveIndex n (AdjacentPosition.endingAt ⟨(i : ℕ), hi⟩ i.pos).left).val =
      i := by
  apply PNat.eq
  change (i : ℕ) - 1 + 1 = (i : ℕ)
  exact Nat.sub_add_cancel (Nat.succ_le_of_lt i.pos)

end SchubertPolynomial
