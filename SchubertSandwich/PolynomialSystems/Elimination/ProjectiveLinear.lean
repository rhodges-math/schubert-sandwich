import SchubertSandwich.PolynomialSystems.Elimination.HomogeneousScaling
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Linear forms with projective root coordinates -/

namespace PolynomialSystems

open MvPolynomial

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K]

/-- The homogeneous linear form with the given coordinate vector. -/
noncomputable def projectiveLinear (v : σ → K) : MvPolynomial σ K :=
  ∑ j, C (v j) * X j

/-- Evaluation of the form is the coordinate pairing. -/
theorem aeval_projectiveLinear (v u : σ → K) :
    aeval u (projectiveLinear v) = ∑ j, v j * u j := by
  simp only [projectiveLinear, map_sum, map_mul, aeval_C, Algebra.algebraMap_self_apply, aeval_X]

/-- The form has exactly the degree of a linear homogeneous polynomial. -/
theorem projectiveLinear_isHomogeneous (v : σ → K) : (projectiveLinear v).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro j _
  simpa only [zero_add] using (isHomogeneous_C σ (v j)).mul (isHomogeneous_X K j)

/-- A nonzero coordinate vector gives a nonzero linear form. -/
theorem projectiveLinear_ne_zero {v : σ → K} (hv : v ≠ 0) : projectiveLinear v ≠ 0 := by
  classical
  intro he
  apply hv
  funext j
  let u : σ → K := fun k => if k = j then 1 else 0
  have h := congrArg (fun p : MvPolynomial σ K => aeval u p) he
  simpa [aeval_projectiveLinear, u] using h

/-- A scalar product of linear forms can move the scale outside the polynomial. -/
theorem projectiveLinear_scale (c : K) (v : σ → K) :
    projectiveLinear (fun i => c * v i) = C c * projectiveLinear v := by
  simp only [projectiveLinear, Finset.mul_sum, map_mul, mul_assoc]

end PolynomialSystems
