import SchubertSandwich.PolynomialSystems.SimpleRoots
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Null critical values of complex polynomial systems

The shared formal Jacobian is the strict complex derivative. A vector in its
kernel remains a kernel vector after restriction to real scalars, so Mathlib's
fixed-dimensional Sard theorem applies directly, including empty coordinate spaces.
-/

noncomputable section

namespace SchubertIntersections

open MeasureTheory Matrix PolynomialSystems
open scoped Classical

variable {σ : Type*} [Fintype σ]

/-- The determinant of the formal Jacobian, before evaluation. -/
def systemJacobianPolynomial (f : σ → MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  (Matrix.of fun i j => MvPolynomial.pderiv j (f i)).det

/-- Evaluating the formal Jacobian determinant gives the shared evaluated Jacobian determinant. -/
theorem aeval_systemJacobianPolynomial (f : σ → MvPolynomial σ ℂ) (x : σ → ℂ) :
    MvPolynomial.aeval x (systemJacobianPolynomial f) = (systemJacobian f x).det :=
  RingHom.map_det (MvPolynomial.aeval (R := ℂ) x).toRingHom
    (Matrix.of fun i j => MvPolynomial.pderiv j (f i))

/-- The real derivative obtained from the shared strict complex polynomial derivative. -/
def systemRealDerivative (f : σ → MvPolynomial σ ℂ) (x : σ → ℂ) :
    (σ → ℂ) →L[ℝ] (σ → ℂ) :=
  ((Matrix.mulVecLin (systemJacobian f x)).toContinuousLinearMap).restrictScalars ℝ

/-- A singular formal complex Jacobian also has singular real derivative. -/
theorem systemRealDerivative_det_eq_zero (f : σ → MvPolynomial σ ℂ) (x : σ → ℂ)
    (hx : (systemJacobian f x).det = 0) : (systemRealDerivative f x).det = 0 := by
  obtain ⟨v, hv, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hx
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
  intro hker
  have hinj := LinearMap.ker_eq_bot.mp hker
  apply hv
  apply hinj
  change systemJacobian f x *ᵥ v = systemJacobian f x *ᵥ (0 : σ → ℂ)
  simpa only [Matrix.mulVec_zero] using hzero

/-- The image of the singular-Jacobian set of a square complex polynomial map is null. -/
theorem volume_system_criticalValues (f : σ → MvPolynomial σ ℂ) :
    volume (systemEval f '' {x | (systemJacobian f x).det = 0}) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := systemRealDerivative f)
  · intro x _hx
    exact ((system_hasStrictFDerivAt f x).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  · intro x hx
    exact systemRealDerivative_det_eq_zero f x hx

end SchubertIntersections
