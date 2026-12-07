import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedRootContinuation
import Mathlib.Algebra.Polynomial.Bivariate

/-! # Slopes of simple algebraic branches over ordered fields -/

namespace PolynomialSystems

open Polynomial Set Filter
open scoped Topology

variable {K : Type*} [Field K]

/-- The divided difference by a linear factor gives the polynomial's increment. -/
theorem eval_divByMonic_linear (p : Polynomial K) (a b : K) :
    p.eval b - p.eval a = (b - a) * (p /ₘ (X - C a)).eval b := by
  have h := congrArg (eval b) (modByMonic_add_div p (X - C a))
  rw [modByMonic_X_sub_C_eq_C_eval, eval_add, eval_C, eval_mul, eval_sub, eval_X, eval_C] at h
  linear_combination -h

/-- The diagonal value of the divided difference is the derivative. -/
theorem eval_divByMonic_linear_self (p : Polynomial K) (a : K) :
    (p /ₘ (X - C a)).eval a = p.derivative.eval a := by
  have h := modByMonic_add_div p (X - C a)
  rw [modByMonic_X_sub_C_eq_C_eval] at h
  have h' := congrArg (fun q : Polynomial K => q.derivative.eval a) h
  simpa only [derivative_add, derivative_mul, derivative_C, derivative_sub, derivative_X,
    sub_zero, eval_add, eval_mul, eval_zero, eval_one, eval_sub, eval_X, eval_C, zero_add,
    sub_self, zero_mul, one_mul, add_zero] using h'

/-- The partial derivative in the coefficient variable of a bivariate
polynomial, with its original variable order restored. -/
noncomputable def bivariateDerivativeFirst (p : Polynomial (Polynomial K)) :
    Polynomial (Polynomial K) :=
  Bivariate.swap (Bivariate.swap p).derivative

private theorem evalEval_swap (p : Polynomial (Polynomial K)) (a b : K) :
    (Bivariate.swap p).evalEval a b = p.evalEval b a := by
  rw [← coe_aevalAeval_eq_evalEval, Bivariate.aevalAeval_swap, coe_aevalAeval_eq_evalEval]

/-- Dividing by the linear displacement gives the exact first-coordinate
increment, with the partial derivative on the diagonal. -/
theorem evalEval_first_dividedDifference (p : Polynomial (Polynomial K)) (a b u : K) :
    let q := Bivariate.swap p /ₘ (X - C (C a))
    p.evalEval b u - p.evalEval a u = (b - a) * q.evalEval u b := by
  let s := evalRingHom u
  let q := Bivariate.swap p /ₘ (X - C (C a))
  have h : q.map s = ((Bivariate.swap p).map s) /ₘ (X - C a) := by
    dsimp only [q]
    rw [map_divByMonic s (monic_X_sub_C _)]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, s, coe_evalRingHom, eval_C]
  have he := eval_divByMonic_linear ((Bivariate.swap p).map s) a b
  rw [← h] at he
  simpa only [s, map_evalRingHom_eval, evalEval_swap] using he

/-- The first-coordinate divided difference evaluates on the diagonal
to the first partial derivative. -/
theorem evalEval_first_dividedDifference_self (p : Polynomial (Polynomial K)) (a u : K) :
    (Bivariate.swap p /ₘ (X - C (C a))).evalEval u a =
      (bivariateDerivativeFirst p).evalEval a u := by
  let s := evalRingHom u
  have he := eval_divByMonic_linear_self ((Bivariate.swap p).map s) a
  rw [derivative_map] at he
  have h : (Bivariate.swap p /ₘ (X - C (C a))).map s =
      ((Bivariate.swap p).map s) /ₘ (X - C a) := by
    rw [map_divByMonic s (monic_X_sub_C _)]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, s, coe_evalRingHom, eval_C]
  rw [← h] at he
  simpa only [s, map_evalRingHom_eval, bivariateDerivativeFirst, evalEval_swap] using he

variable [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K]

/-- Bivariate evaluation along continuous coordinates is continuous. -/
theorem continuousAt_evalEval {a b : K → K} {x : K}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (p : Polynomial (Polynomial K)) :
    ContinuousAt (fun t => p.evalEval (a t) (b t)) x := by
  simp_rw [← map_evalRingHom_eval, ← eval₂_eq_eval_map, eval₂_eq_sum_range]
  generalize Finset.range (p.natDegree + 1) = S
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (continuousAt_const (x := x) (y := (0 : K)))
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi, coe_evalRingHom]
    exact (((p.coeff i).continuous.continuousAt.comp ha).mul (hb.pow i)).add ih

/-- A continuous branch of simple roots has the usual implicit
slope. The difference quotient argument uses only ordered-field
continuity and the polynomial identities. -/
theorem tendsto_slope_simple_algebraic_branch (p : Polynomial (Polynomial K))
    (r : K → K) {a : K} (hr : ContinuousAt r a) (hroot : ∀ᶠ t in 𝓝 a, p.evalEval t (r t) = 0)
    (hregular : p.derivative.evalEval a (r a) ≠ 0) :
    Tendsto (fun t => (r t - r a) / (t - a)) (𝓝[≠] a)
      (𝓝 (-(bivariateDerivativeFirst p).evalEval a (r a) / p.derivative.evalEval a (r a))) := by
  let A := Bivariate.swap p /ₘ (X - C (C a))
  let B := (p.map (evalRingHom a)) /ₘ (X - C (r a))
  have hdiagA := evalEval_first_dividedDifference_self p a (r a)
  have hdiagB : B.eval (r a) = p.derivative.evalEval a (r a) := by
    dsimp only [B]
    rw [eval_divByMonic_linear_self, derivative_map, map_evalRingHom_eval]
  have hA : ContinuousAt (fun t => A.evalEval (r t) t) a :=
    continuousAt_evalEval hr continuousAt_id A
  have hB : ContinuousAt (fun t => B.eval (r t)) a := B.continuous.continuousAt.comp hr
  have hb0 : B.eval (r a) ≠ 0 := hdiagB.symm ▸ hregular
  have hlim : ContinuousAt (fun t => -(A.evalEval (r t) t) / B.eval (r t)) a := hA.neg.div hB hb0
  have hh := (hlim.continuousWithinAt (s := {a}ᶜ)).tendsto
  change Tendsto _ _ (𝓝 (-A.evalEval (r a) a / B.eval (r a))) at hh
  rw [show A.evalEval (r a) a = _ from hdiagA, hdiagB] at hh
  apply hh.congr'
  have hBne : ∀ᶠ t in 𝓝 a, B.eval (r t) ≠ 0 :=
    hB.tendsto.eventually (isOpen_compl_singleton.mem_nhds hb0)
  have ha : p.evalEval a (r a) = 0 :=
    mem_of_mem_nhds (x := a) (s := {t | p.evalEval t (r t) = 0}) hroot
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hroot,
    eventually_nhdsWithin_of_eventually_nhds hBne, self_mem_nhdsWithin (s := {a}ᶜ) (a := a)]
    with t ht hrB hta
  have hAt := evalEval_first_dividedDifference p a t (r t)
  rw [ht, zero_sub] at hAt
  have hBt := eval_divByMonic_linear (p.map (evalRingHom a)) (r a) (r t)
  rw [map_evalRingHom_eval, map_evalRingHom_eval, ha, sub_zero] at hBt
  change -p.evalEval a (r t) = (t - a) * A.evalEval (r t) t at hAt
  change p.evalEval a (r t) = (r t - r a) * B.eval (r t) at hBt
  have htn : t - a ≠ 0 := sub_ne_zero.mpr hta
  apply (div_eq_div_iff hrB htn).2
  linear_combination hAt + hBt

end PolynomialSystems
