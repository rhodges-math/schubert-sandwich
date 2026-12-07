import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Triangular unitary matrices

A triangular unitary matrix is diagonal: its inverse is triangular, while
unitarity identifies that inverse with the adjoint.

## Main results

* `unitary_upper_isDiag` identifies triangular unitary matrices as diagonal.
* `unitary_isDiag_iff` characterizes diagonal unitaries by triangularity.
-/

namespace SchubertIntersections

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {R : Type v} [CommRing R] [StarRing R]

/-- An upper triangular unitary matrix is diagonal. -/
theorem unitary_upper_isDiag (U : Matrix.unitaryGroup ι R)
    (hU : (U : Matrix ι ι R).BlockTriangular id) : (U : Matrix ι ι R).IsDiag := by
  let : Invertible (U : Matrix ι ι R) := (Unitary.isUnit_coe (U := U)).invertible
  have hinv : (star (U : Matrix ι ι R)).BlockTriangular id := by
    rw [← Matrix.inv_eq_left_inv (Unitary.star_mul_self_of_mem U.prop)]
    exact Matrix.blockTriangular_inv_of_blockTriangular hU
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hzero := hinv (i := j) (j := i) hlt
    simpa only [Matrix.star_apply, star_eq_zero] using hzero
  · exact hU hgt

/-- For a unitary matrix, being diagonal is equivalent to being upper triangular. -/
theorem unitary_isDiag_iff (U : Matrix.unitaryGroup ι R) :
    (U : Matrix ι ι R).IsDiag ↔ (U : Matrix ι ι R).BlockTriangular id := by
  constructor
  · intro h i j hij
    exact h (ne_of_gt hij)
  · exact unitary_upper_isDiag U

end SchubertIntersections
