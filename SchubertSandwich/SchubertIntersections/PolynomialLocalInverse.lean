import SchubertSandwich.SchubertIntersections.PolynomialCriticalValues
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Local inverse functions at regular polynomial points

The shared strict derivative and the genuine nonsingular formal Jacobian give
the inverse function theorem without requiring the polynomial value to be zero.
-/

noncomputable section

namespace SchubertIntersections

open PolynomialSystems
open scoped Classical

/-- A square complex polynomial system is a local homeomorphism at every regular point. -/
theorem isLocalHomeomorphOn_systemEval_regular {σ : Type*} [Fintype σ]
    (f : σ → MvPolynomial σ ℂ) :
    IsLocalHomeomorphOn (systemEval f) {x | (systemJacobian f x).det ≠ 0} := by
  intro x hx
  let L : (σ → ℂ) ≃L[ℂ] (σ → ℂ) :=
    (Matrix.toLinearEquiv (Pi.basisFun ℂ σ) (systemJacobian f x)
      (isUnit_iff_ne_zero.mpr hx)).toContinuousLinearEquiv
  have hL : L.toContinuousLinearMap =
      (Matrix.mulVecLin (systemJacobian f x)).toContinuousLinearMap := by
    ext v i
    rfl
  have hd : HasStrictFDerivAt (systemEval f) L.toContinuousLinearMap x := by
    rw [hL]
    exact system_hasStrictFDerivAt f x
  exact ⟨hd.toOpenPartialHomeomorph (systemEval f), hd.mem_toOpenPartialHomeomorph_source, rfl⟩

end SchubertIntersections
