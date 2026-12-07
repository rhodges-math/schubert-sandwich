import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Roots

/-! # Scalar shifts of a finite matrix

A scalar shift of a finite square matrix is invertible outside a finite set of scalars.
The characteristic polynomial identifies the exceptional set.
-/

namespace PolynomialSystems

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Only finitely many scalar shifts of a square matrix have zero determinant. -/
theorem finite_singular_shifts (A : Matrix ι ι K) :
    {ε : K | Matrix.det (Matrix.scalar ι ε + A) = 0}.Finite := by
  have hfinite := Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic (-A)).ne_zero
  refine hfinite.subset ?_
  intro ε hε
  change (-A).charpoly.eval ε = 0
  rw [Matrix.eval_charpoly, sub_neg_eq_add]
  exact hε


end PolynomialSystems
