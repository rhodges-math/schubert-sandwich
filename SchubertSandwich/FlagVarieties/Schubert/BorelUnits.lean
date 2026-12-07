import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Invertible upper triangular matrices

The upper triangular general linear matrices form the Borel factors of
matrix double cells. Their diagonal entries are units over every commutative ring.
-/

namespace SchubertIntersections

universe u

/-- Upper triangular invertible matrices over a commutative ring. -/
abbrev UpperUnits (n : ℕ) (R : Type u) [CommRing R] :=
  {b : Matrix.GeneralLinearGroup (Fin n) R //
    (b : Matrix (Fin n) (Fin n) R).IsUpperTriangular}

/-- Each diagonal entry of an invertible upper triangular matrix is a unit. -/
theorem isUnit_diag_upper {R : Type u} [CommRing R] {n : ℕ}
    {b : Matrix (Fin n) (Fin n) R} (hb : b.IsUpperTriangular) (hdet : IsUnit b.det)
    (i : Fin n) : IsUnit (b i i) := by
  rw [Matrix.det_of_isUpperTriangular hb] at hdet
  exact IsUnit.prod_univ_iff.mp hdet i

end SchubertIntersections
