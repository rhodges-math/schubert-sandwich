import SchubertSandwich.SchubertIntersections.UnitaryTriangular
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# The subgroup of diagonal unitary frames

Diagonal unitary matrices form a subgroup. In the usual matrix topology this
subgroup is closed, since triangularity is given by vanishing matrix entries.

## Main definitions

* `diagonalUnitarySubgroup` is the subgroup of diagonal unitary matrices.

## Main results

* `isClosed_diagonalUnitarySubgroup` gives closedness of this subgroup.
-/

namespace SchubertIntersections

universe u v

/-- The subgroup of unitary matrices acting by separate phases on the coordinates. -/
def diagonalUnitarySubgroup (ι : Type u) [Fintype ι] [DecidableEq ι]
    (R : Type v) [CommRing R] [StarRing R] : Subgroup (Matrix.unitaryGroup ι R) where
  carrier := {U | (U : Matrix ι ι R).IsDiag}
  one_mem' := Matrix.isDiag_one
  mul_mem' {A B} hA hB := by
    change (A : Matrix ι ι R).IsDiag at hA
    change (B : Matrix ι ι R).IsDiag at hB
    change ((A : Matrix ι ι R) * (B : Matrix ι ι R)).IsDiag
    rw [← hA.diagonal_diag, ← hB.diagonal_diag, Matrix.diagonal_mul_diagonal]
    exact Matrix.isDiag_diagonal _
  inv_mem' {A} hA := by
    change (A : Matrix ι ι R).IsDiag at hA
    change (star (A : Matrix ι ι R)).IsDiag
    rw [Matrix.star_eq_conjTranspose]
    exact hA.conjTranspose

/-- Membership in the diagonal unitary subgroup means vanishing off the diagonal. -/
theorem mem_diagonalUnitarySubgroup {ι : Type u} [Fintype ι] [DecidableEq ι]
    {R : Type v} [CommRing R] [StarRing R] (U : Matrix.unitaryGroup ι R) :
    U ∈ diagonalUnitarySubgroup ι R ↔ (U : Matrix ι ι R).IsDiag := Iff.rfl

/-- The diagonal unitary subgroup is closed in the product matrix topology. -/
theorem isClosed_diagonalUnitarySubgroup {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {R : Type v} [CommRing R] [StarRing R]
    [TopologicalSpace R] [T2Space R] :
    IsClosed (diagonalUnitarySubgroup ι R : Set (Matrix.unitaryGroup ι R)) := by
  have heq : (diagonalUnitarySubgroup ι R : Set (Matrix.unitaryGroup ι R)) =
      {U : Matrix.unitaryGroup ι R | (U : Matrix ι ι R).BlockTriangular id} := by
    ext U
    exact unitary_isDiag_iff U
  rw [heq]
  have hclosed : IsClosed {M : Matrix ι ι R | M.BlockTriangular id} :=
    isClosed_setOfPred_blockTriangular
  exact hclosed.preimage continuous_subtype_val

end SchubertIntersections
