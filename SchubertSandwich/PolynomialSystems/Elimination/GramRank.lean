import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # The vanishing Gram determinant and maximal minors of a real matrix -/

namespace PolynomialSystems

open Matrix
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The determinant of the real row Gram matrix is nonnegative. -/
theorem gram_det_nonneg (M : Matrix ι κ ℝ) : 0 ≤ (M * M.transpose).det := by
  have h := Matrix.posSemidef_self_mul_conjTranspose M
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h.det_nonneg

/-- If the row Gram determinant vanishes, every square minor using all rows vanishes. -/
theorem maximalMinor_det_zero_of_gram_det_zero (M : Matrix ι κ ℝ)
    (h : (M * M.transpose).det = 0) (cols : ι → κ) :
    (M.submatrix id cols).det = 0 := by
  obtain ⟨w, hw, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let v := M.transpose *ᵥ w
  have hvv : v ⬝ᵥ v = 0 := by
    calc
      v ⬝ᵥ v = w ⬝ᵥ (M *ᵥ v) := Matrix.dotProduct_transpose_mulVec M v w
      _ = w ⬝ᵥ ((M * M.transpose) *ᵥ w) := by rw [show v = M.transpose *ᵥ w from rfl,
        Matrix.mulVec_mulVec]
      _ = 0 := by rw [hz, dotProduct_zero]
  have hv : v = 0 := dotProduct_self_eq_zero.mp hvv
  let N := M.submatrix id cols
  have hN : N.transpose *ᵥ w = 0 := by
    funext i
    exact congrFun hv (cols i)
  have he := Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw, hN⟩
  rwa [Matrix.det_transpose] at he

end PolynomialSystems
