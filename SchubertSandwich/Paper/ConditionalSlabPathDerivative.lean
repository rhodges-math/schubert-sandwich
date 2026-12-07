import SchubertSandwich.Paper.ConditionalTargetIntervals
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Differentiating a path through a chart slab -/

namespace Sandwich

open Set Filter
open scoped Topology

private theorem chartOutput_deriv {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {f : (ι → ℝ) → Fin d → ℝ} {v : ℝ → ι → ℝ} {s : ℝ}
    (hf : DifferentiableAt ℝ f (v s)) (hv : DifferentiableAt ℝ v s) (i : Fin d) :
    HasDerivAt (fun t => f (v t) i)
      (∑ j, (fderiv ℝ f (v s) (Pi.single j 1)) i * deriv (fun t => v t j) s) s := by
  let p : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let A := fderiv ℝ f (v s)
  let D := deriv v s
  have h := (p.hasFDerivAt.comp (v s) hf.hasFDerivAt).comp_hasDerivAt s hv.hasDerivAt
  have hd (j : ι) : D j = deriv (fun t => v t j) s := by
    have hp : HasDerivAt (fun t => v t j) (D j) s :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).hasFDerivAt.comp_hasDerivAt s
        hv.hasDerivAt
    exact hp.deriv.symm
  have he : (A D) i = ∑ j, (A (Pi.single j 1)) i * deriv (fun t => v t j) s := by
    have hD : (∑ j : ι, Pi.single j (D j)) = D := by
      ext k
      simp only [Finset.sum_apply, Finset.sum_pi_single, Finset.mem_univ, ite_true]
    conv_lhs => rw [← hD]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : Pi.single j (D j) = (D j) • Pi.single j (1 : ℝ) := by
      ext k
      by_cases hk : k = j
      · subst k
        simp
      · simp [Pi.single_eq_of_ne hk]
    rw [hs, map_smul, Pi.smul_apply, smul_eq_mul, hd, mul_comm]
  rw [← he]
  exact h

end Sandwich
