import SchubertSandwich.PolynomialSystems.SimpleRoots
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # Complexification of real polynomial systems

Coefficient extension preserves evaluated formal Jacobians, their determinant, total
degree and simple roots. The source-coordinate embedding is injective in every dimension.
-/

namespace PolynomialSystems

open MvPolynomial
open scoped Classical

variable {σ : Type*} [Fintype σ]

/-- Extend the coefficients of each real polynomial equation to the complex numbers. -/
noncomputable def complexifySystem (f : σ → MvPolynomial σ ℝ) : σ → MvPolynomial σ ℂ :=
  fun i => (f i).map (algebraMap ℝ ℂ)

omit [Fintype σ] in
/-- Evaluating a coefficient-extended polynomial at real coordinates commutes with inclusion. -/
theorem aeval_complexify (p : MvPolynomial σ ℝ) (x : σ → ℝ) :
    aeval (fun i => (x i : ℂ)) (p.map (algebraMap ℝ ℂ)) = (aeval x p : ℂ) := by
  change eval (fun i => (x i : ℂ)) (p.map (algebraMap ℝ ℂ)) =
    (algebraMap ℝ ℂ) (eval x p)
  rw [eval_map]
  exact (eval₂_comp (algebraMap ℝ ℂ) x p).symm

omit [Fintype σ] in
/-- The evaluated complex Jacobian is the coefficientwise image of the real Jacobian. -/
theorem systemJacobian_complexify (f : σ → MvPolynomial σ ℝ) (x : σ → ℝ) :
    systemJacobian (complexifySystem f) (fun i => (x i : ℂ)) =
      (systemJacobian f x).map (algebraMap ℝ ℂ) := by
  ext i j
  change aeval (fun k => (x k : ℂ)) (pderiv j ((f i).map (algebraMap ℝ ℂ))) =
    (aeval x (pderiv j (f i)) : ℂ)
  rw [pderiv_map]
  exact aeval_complexify (pderiv j (f i)) x

/-- Complexification preserves the evaluated Jacobian determinant exactly. -/
theorem det_systemJacobian_complexify (f : σ → MvPolynomial σ ℝ) (x : σ → ℝ) :
    (systemJacobian (complexifySystem f) (fun i => (x i : ℂ))).det =
      ((systemJacobian f x).det : ℂ) := by
  rw [systemJacobian_complexify]
  exact ((algebraMap ℝ ℂ).map_det (systemJacobian f x)).symm

/-- Every simple real root becomes a simple complex root of the coefficient-extended system. -/
theorem IsSimpleRoot.complexify {f : σ → MvPolynomial σ ℝ} {x : σ → ℝ}
    (hx : IsSimpleRoot f x) : IsSimpleRoot (complexifySystem f) (fun i => (x i : ℂ)) := by
  constructor
  · intro i
    rw [complexifySystem, aeval_complexify, hx.1 i, Complex.ofReal_zero]
  · rw [det_systemJacobian_complexify]
    exact_mod_cast hx.2

omit [Fintype σ] in
/-- Including a real coordinate vector in the complex coordinate space is injective. -/
theorem real_coordinates_injective :
    Function.Injective (fun x : σ → ℝ => fun i => (x i : ℂ)) := by
  intro x y hxy
  funext i
  exact Complex.ofReal_injective (congrFun hxy i)

omit [Fintype σ] in
/-- Extending real coefficients preserves every polynomial's total degree. -/
theorem totalDegree_complexify (p : MvPolynomial σ ℝ) :
    (p.map (algebraMap ℝ ℂ)).totalDegree = p.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective p (show Function.Injective (algebraMap ℝ ℂ) from
    Complex.ofReal_injective)]

end PolynomialSystems
