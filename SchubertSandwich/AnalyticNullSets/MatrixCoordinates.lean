import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Rectangular matrix coordinates

Flattened finite coordinates with their supremum norm identify continuously and linearly
with rectangular matrices equipped with the Frobenius norm, over either ℝ or ℂ.
-/

namespace AnalyticNullSets

open scoped Classical Matrix.Norms.Frobenius

variable {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [RCLike 𝕜]

/-- Flattened rectangular coordinates identified continuously with their matrix. -/
noncomputable def matrixCoordinateEquiv : (ι × κ → 𝕜) ≃L[𝕜] Matrix ι κ 𝕜 :=
  ({ toFun := fun z => Matrix.of fun i j => z (i, j)
     invFun := fun A ij => A ij.1 ij.2
     left_inv := by intro z; rfl
     right_inv := by intro A; rfl
     map_add' := by intro z w; rfl
     map_smul' := by intro c z; rfl } :
    (ι × κ → 𝕜) ≃ₗ[𝕜] Matrix ι κ 𝕜).toContinuousLinearEquiv

/-- The matrix corresponding to flat coordinates has the specified coordinate at each entry. -/
@[simp] private theorem matrixCoordinateEquiv_apply (z : ι × κ → 𝕜) (i : ι) (j : κ) :
    matrixCoordinateEquiv z i j = z (i, j) :=
  rfl

/-- The inverse matrix-coordinate equivalence records the indicated matrix entry. -/
@[simp] private theorem matrixCoordinateEquiv_symm_apply (A : Matrix ι κ 𝕜) (ij : ι × κ) :
    matrixCoordinateEquiv.symm A ij = A ij.1 ij.2 :=
  rfl

end AnalyticNullSets
