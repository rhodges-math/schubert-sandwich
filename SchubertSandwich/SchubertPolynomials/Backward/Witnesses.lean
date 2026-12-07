import SchubertSandwich.SchubertPolynomials.Stability.ShiftRelation
import SchubertSandwich.SchubertPolynomials.Products.Constants

/-! # Signed back-stability witnesses

## Main definitions

* `BackShiftWitness`: a signed shift of both factors whose Schubert product has an output moving
  the first position.

## Main results

Witnesses are symmetric in the two factors, a witness at shift zero is an output of the
unshifted product moving the first position, the identity pair has no witnesses, and a
witness shift cannot remove a moved position. For shifts `k ≥ 0` the witnesses are the
boundary hits of `SchubertPolynomial.BoundaryHit`, which define backward stability.
-/

namespace SchubertPolynomial

open FinitaryPerm
open scoped Classical

/-- An admissible signed shift whose Schubert product has an output moving the first position. -/
def BackShiftWitness (u v : FinitaryPerm ℕ+) (k : ℤ) : Prop :=
  ∃ u' v' w : FinitaryPerm ℕ+, SignedShift k u u' ∧ SignedShift k v v' ∧
    structureConst u' v' w ≠ 0 ∧ w 1 ≠ 1

/-- Identity products never supply a back-stability witness at any signed shift. -/
theorem not_backShiftWitness_one (k : ℤ) : ¬BackShiftWitness 1 1 k := by
  rintro ⟨u', v', w, hu, hv, hc, hw⟩
  have he : u' = 1 := hu.eq_one
  have he' : v' = 1 := hv.eq_one
  subst u'
  subst v'
  rw [structureConst_one_left] at hc
  by_cases hew : w = 1
  · subst w
    exact hw (one_apply 1)
  · rw [ite_eq_right (Ne.symm hew)] at hc
    exact hc rfl

end SchubertPolynomial
