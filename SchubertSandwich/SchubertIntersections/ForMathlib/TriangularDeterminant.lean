import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Determinants with injective triangular labels

A square matrix triangular with respect to distinct ordered labels has
determinant equal to the product of its diagonal entries. The labels need not
be the original order on the index type.

## Main results

* `Matrix.BlockTriangular.det_eq_prod_diag_of_injective` permits arbitrary injective labels.
-/

namespace Matrix

universe u v w

/-- Triangularity with respect to injective ordered labels determines the determinant. -/
theorem BlockTriangular.det_eq_prod_diag_of_injective {R : Type u} [CommRing R]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {α : Type w} [LinearOrder α]
    {M : Matrix ι ι R} {b : ι → α} (h : M.BlockTriangular b) (hb : Function.Injective b) :
    M.det = ∏ i, M i i := by
  let : LinearOrder ι := LinearOrder.lift' b hb
  exact Matrix.det_of_isUpperTriangular h

end Matrix
