import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # The analytic differential agrees with the polynomial gradient

The identity is first proved along an affine line. Both partial derivatives
and analytic derivatives obey the same product rule, and uniqueness of the
derivative then identifies the evaluated Jacobian.
-/

namespace RealAlgebraicSets

open MvPolynomial
open scoped ContDiff

variable {ι : Type*} [Fintype ι]

/-- A multivariate polynomial evaluates to a smooth real function. -/
theorem contDiff_eval_mvPolynomial (p : MvPolynomial ι ℝ) {s : ℕ∞ω} :
    ContDiff ℝ s (fun x : ι → ℝ => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (contDiff_const : ContDiff ℝ s fun _ : ι → ℝ => a)
  | add a b ha hb => simpa only [eval_add] using ha.add hb
  | mul_X a j ha =>
    simpa only [map_mul, eval_X, ContinuousLinearMap.proj_apply] using
      ha.mul ((ContinuousLinearMap.proj j).contDiff)

private theorem hasDerivAt_affine_line (x v : ι → ℝ) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  have h : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  exact h.const_add x

/-- The directional derivative of evaluation is the dot product with the
formal partial derivatives. -/
theorem hasDerivAt_eval_affine_line (p : MvPolynomial ι ℝ) (x v : ι → ℝ) :
    HasDerivAt (fun t : ℝ => eval (x + t • v) p) (∑ i, eval x (pderiv i p) * v i) 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [pderiv_C, eval_C, map_zero, zero_mul, Finset.sum_const_zero] using
      (hasDerivAt_const (0 : ℝ) a)
  | add a b ha hb =>
    have h := HasDerivAt.add ha hb
    change HasDerivAt (fun t : ℝ => eval (x + t • v) a + eval (x + t • v) b) _ 0 at h
    simpa only [eval_add, map_add, add_mul, Finset.sum_add_distrib] using h
  | mul_X a j ha =>
    have hj : HasDerivAt (fun t : ℝ => x j + t * v j) (v j) 0 := by
      have ht : HasDerivAt (fun t : ℝ => t * v j) (v j) 0 := by
        simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const (v j)
      exact ht.const_add (x j)
    have h := ha.mul hj
    change HasDerivAt (fun t : ℝ => eval (x + t • v) a * (x j + t * v j)) _ 0 at h
    have heq : (∑ i, eval x (pderiv i (a * X j)) * v i) =
        eval x a * v j + (x j) * ∑ i, eval x (pderiv i a) * v i := by
      simp only [pderiv_mul, eval_add, map_mul, eval_X, pderiv_X, add_mul, Finset.sum_add_distrib]
      rw [add_comm, Finset.mul_sum]
      have hd : (∑ i, eval x a * eval x (Pi.single (M := fun _ : ι => MvPolynomial ι ℝ) i 1 j) *
          v i) = eval x a * v j := by
        simp [Pi.single_apply, mul_ite]
      rw [hd, add_right_inj]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [heq]
    simpa only [map_mul, eval_X, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
      zero_smul, add_zero, mul_zero, zero_mul, add_comm, mul_comm] using h

/-- The analytic derivative in any direction equals the evaluated formal Jacobian row. -/
theorem fderiv_eval_mvPolynomial_apply (p : MvPolynomial ι ℝ) (x v : ι → ℝ) :
    fderiv ℝ (fun y : ι → ℝ => eval y p) x v = ∑ i, eval x (pderiv i p) * v i := by
  have h := (contDiff_eval_mvPolynomial p (s := 1)).differentiable (by norm_num) x
  have hc := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_affine_line x v)
    (show x = x + (0 : ℝ) • v by simp)
  exact hc.deriv.symm.trans (hasDerivAt_eval_affine_line p x v).deriv

end RealAlgebraicSets
