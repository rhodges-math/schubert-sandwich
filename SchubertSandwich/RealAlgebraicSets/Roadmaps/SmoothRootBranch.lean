import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # Smoothness of continuous branches with simple polynomial roots -/

namespace RealAlgebraicSets

open Filter Set Polynomial
open scoped Topology ContDiff

private theorem contDiff_univariateEvaluation (p : Polynomial ℝ) :
    ContDiff ℝ 1 (fun t : ℝ => p.eval t) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simpa only [Polynomial.eval_add] using hf.add hg
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    fun_prop

/-- Evaluation of a real bivariate polynomial is continuously differentiable. -/
theorem contDiff_bivariateEvaluation (p : Polynomial (Polynomial ℝ)) :
    ContDiff ℝ 1 (fun u : ℝ × ℝ => p.evalEval u.1 u.2) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [evalEval_add] using hp.add hq
  | monomial n c =>
    simp only [Polynomial.evalEval, Polynomial.eval_monomial, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C]
    have hc : ContDiff ℝ 1 (fun u : ℝ × ℝ => c.eval u.1) :=
      (contDiff_univariateEvaluation c).comp contDiff_fst
    have hp : ContDiff ℝ 1 (fun u : ℝ × ℝ => u.2 ^ n) := contDiff_snd.pow n
    exact hc.mul hp

private theorem partialDerivative_bivariateEvaluation (p : Polynomial (Polynomial ℝ)) (t z : ℝ) :
    (fderiv ℝ (fun u : ℝ × ℝ => p.evalEval u.1 u.2) (t, z) ∘L .inr ℝ ℝ ℝ) 1 =
      ((p.map (evalRingHom t)).derivative).eval z := by
  let Q (u : ℝ × ℝ) := p.evalEval u.1 u.2
  let H (x : ℝ) := (t, x)
  have hH : HasFDerivAt H (.inr ℝ ℝ ℝ) z := by
    simpa only [H, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
      ((ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt (x := z)).const_add (t, 0)
  have hQ : HasFDerivAt Q (fderiv ℝ Q (t, z)) (H z) :=
    ((contDiff_bivariateEvaluation p).differentiable one_ne_zero _).hasFDerivAt
  have h := (hQ.comp z hH).hasDerivAt
  have hcomp : Q ∘ H = fun x => (p.map (evalRingHom t)).eval x := by
    funext x
    exact (map_evalRingHom_eval t x p).symm
  rw [hcomp] at h
  exact h.unique ((p.map (evalRingHom t)).hasDerivAt z)

end RealAlgebraicSets
