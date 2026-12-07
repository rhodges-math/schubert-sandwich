import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Simple zeros of real or complex polynomial systems

The Jacobian has equations as rows and variables as columns. Its entries are evaluations
of the formal partial derivatives, and it induces the strict derivative of evaluation.
-/

namespace PolynomialSystems

open MvPolynomial
open scoped Classical

variable {σ : Type*} [Fintype σ]
variable {𝕜 : Type*} [RCLike 𝕜]

/-- Evaluate every equation of a polynomial system at the same point. -/
noncomputable def systemEval (f : σ → MvPolynomial σ 𝕜) (x : σ → 𝕜) : σ → 𝕜 :=
  fun i => aeval x (f i)

/-- The evaluated formal Jacobian, with equations as rows and variables as columns. -/
noncomputable def systemJacobian (f : σ → MvPolynomial σ 𝕜) (x : σ → 𝕜) : Matrix σ σ 𝕜 :=
  Matrix.of fun i j => aeval x (pderiv j (f i))

/-- A simple zero satisfies every equation and has a nonsingular formal Jacobian. -/
def IsSimpleRoot (f : σ → MvPolynomial σ 𝕜) (x : σ → 𝕜) : Prop :=
  (∀ i, aeval x (f i) = 0) ∧ (systemJacobian f x).det ≠ 0

/-- A simple root evaluates the whole system to the zero coordinate vector. -/
theorem IsSimpleRoot.eval_eq_zero {f : σ → MvPolynomial σ 𝕜} {x : σ → 𝕜}
    (hx : IsSimpleRoot f x) : systemEval f x = 0 := by
  funext i
  exact hx.1 i

/-- The derivative of one evaluated polynomial as the sum of its coordinate partials. -/
noncomputable def evalDerivative (p : MvPolynomial σ 𝕜) (x : σ → 𝕜) :
    (σ → 𝕜) →L[𝕜] 𝕜 :=
  ∑ j, aeval x (pderiv j p) • ContinuousLinearMap.proj j

/-- Applying the polynomial derivative is the coordinate pairing with its formal partials. -/
theorem evalDerivative_apply (p : MvPolynomial σ 𝕜) (x v : σ → 𝕜) :
    evalDerivative p x v = ∑ j, aeval x (pderiv j p) * v j := by
  simp [evalDerivative]

private theorem evalDerivative_add (p q : MvPolynomial σ 𝕜) (x : σ → 𝕜) :
    evalDerivative (p + q) x = evalDerivative p x + evalDerivative q x := by
  ext v
  simp [evalDerivative_apply, add_mul, Finset.sum_add_distrib]

private theorem evalDerivative_mul_X (p : MvPolynomial σ 𝕜) (x : σ → 𝕜) (i : σ) :
    evalDerivative (p * X i) x =
      aeval x p • ContinuousLinearMap.proj i + x i • evalDerivative p x := by
  ext v
  simp [evalDerivative_apply, Pi.single_apply, apply_ite,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm]

/-- Formal partial derivatives give the strict derivative of polynomial evaluation. -/
theorem aeval_hasStrictFDerivAt (p : MvPolynomial σ 𝕜) (x : σ → 𝕜) :
    HasStrictFDerivAt (fun y => aeval y p) (evalDerivative p x) x := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hzero : evalDerivative (C c) x = 0 := by
      ext v
      simp [evalDerivative_apply]
    rw [hzero]
    simpa using (hasStrictFDerivAt_const (𝕜 := 𝕜) c x)
  | add p q hp hq =>
    simpa only [map_add, evalDerivative_add] using hp.fun_add hq
  | mul_X p i hp =>
    simpa only [map_mul, aeval_X, evalDerivative_mul_X] using
      hp.fun_mul (hasStrictFDerivAt_apply i x)

/-- The formal Jacobian induces the strict derivative of the polynomial system. -/
theorem system_hasStrictFDerivAt (f : σ → MvPolynomial σ 𝕜) (x : σ → 𝕜) :
    HasStrictFDerivAt (systemEval f)
      (Matrix.mulVecLin (systemJacobian f x)).toContinuousLinearMap x := by
  apply hasStrictFDerivAt_pi'.mpr
  intro i
  have hderivative : (ContinuousLinearMap.proj i).comp
      (Matrix.mulVecLin (systemJacobian f x)).toContinuousLinearMap = evalDerivative (f i) x := by
    ext v
    change (∑ j, systemJacobian f x i j * v j) = evalDerivative (f i) x v
    rw [evalDerivative_apply]
    rfl
  change HasStrictFDerivAt (fun y => aeval y (f i)) _ x
  rw [hderivative]
  exact aeval_hasStrictFDerivAt (f i) x

/-- The Jacobian at a simple root gives a continuous linear equivalence. -/
noncomputable def IsSimpleRoot.derivativeEquiv {f : σ → MvPolynomial σ 𝕜} {x : σ → 𝕜}
    (hx : IsSimpleRoot f x) : (σ → 𝕜) ≃L[𝕜] (σ → 𝕜) :=
  (Matrix.toLinearEquiv (Pi.basisFun 𝕜 σ) (systemJacobian f x)
    (isUnit_iff_ne_zero.mpr hx.2)).toContinuousLinearEquiv

/-- The derivative equivalence at a simple root induces its evaluated formal Jacobian. -/
theorem IsSimpleRoot.derivativeEquiv_coe {f : σ → MvPolynomial σ 𝕜} {x : σ → 𝕜}
    (hx : IsSimpleRoot f x) : hx.derivativeEquiv.toContinuousLinearMap =
      (Matrix.mulVecLin (systemJacobian f x)).toContinuousLinearMap := by
  ext v i
  rfl

end PolynomialSystems
