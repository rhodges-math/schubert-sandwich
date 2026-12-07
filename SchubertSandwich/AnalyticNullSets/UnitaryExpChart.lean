import SchubertSandwich.AnalyticNullSets.SkewCoordinates
import SchubertSandwich.AnalyticNullSets.MatrixCoordinates
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Complex exponential coordinates through the unitary group

The explicit skew-Hermitian generators form a complex coordinate equivalence. Their
exponential is unitary at real coordinates and has invertible derivative at zero.
-/

namespace AnalyticNullSets

open Set Filter
open scoped Classical Topology Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Complex coordinates expressed in the explicit skew-Hermitian generator basis. -/
noncomputable def skewCoordinateChart : (ι × ι → ℂ) ≃L[ℂ] Matrix ι ι ℂ :=
  (matrixCoordinateEquiv (κ := ι)).trans skewCoordinatesContinuous

/-- The exponential chart using the explicit skew-Hermitian coordinate generators. -/
noncomputable def unitaryExpChart (z : ι × ι → ℂ) : Matrix ι ι ℂ :=
  NormedSpace.exp (skewCoordinateChart z)

/-- Real coordinates in the exponential chart give unitary matrices. -/
theorem unitaryExpChart_real_mem (r : ι × ι → ℝ) :
    unitaryExpChart (fun ij => (r ij : ℂ)) ∈ Matrix.unitaryGroup ι ℂ := by
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    (skewCoordinates_real_mem (Matrix.of fun i j => r (i, j)))

/-- The exponential chart sends zero coordinates to the identity matrix. -/
theorem unitaryExpChart_zero : unitaryExpChart (0 : ι × ι → ℂ) = 1 := by
  simp [unitaryExpChart]

/-- The exponential chart is complex analytic at every complex coordinate vector. -/
theorem unitaryExpChart_analytic (z : ι × ι → ℂ) : AnalyticAt ℂ unitaryExpChart z := by
  exact (NormedSpace.exp_analytic (𝕂 := ℂ) (skewCoordinateChart z)).comp
    (f := skewCoordinateChart) (skewCoordinateChart.analyticAt z)

/-- The chart derivative at zero is the explicit complex coordinate equivalence. -/
theorem unitaryExpChart_hasStrictFDerivAt : HasStrictFDerivAt unitaryExpChart
    (skewCoordinateChart (ι := ι)).toContinuousLinearMap 0 := by
  have hexp : HasStrictFDerivAt NormedSpace.exp
      (1 : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) (skewCoordinateChart 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_exp_zero
  have hcomp := hexp.comp 0 (skewCoordinateChart (ι := ι)).hasStrictFDerivAt
  exact hcomp.congr_fderiv (by ext z i j; rfl)

/-- The range of the complex exponential chart contains a neighborhood of the identity. -/
theorem unitaryExpChart_range_mem_nhds :
    Set.range (unitaryExpChart (ι := ι)) ∈ 𝓝 (1 : Matrix ι ι ℂ) := by
  have hright := (unitaryExpChart_hasStrictFDerivAt (ι := ι)).eventually_right_inverse
  have hmem : Set.range (unitaryExpChart (ι := ι)) ∈ 𝓝 (unitaryExpChart 0) := by
    filter_upwards [hright] with A hA
    exact ⟨_, hA⟩
  rwa [unitaryExpChart_zero] at hmem

end AnalyticNullSets
