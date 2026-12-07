import SchubertSandwich.RealAlgebraicSets.Roadmaps.SimpleArcSlope
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Smoothness of the selected real coordinate branches -/

namespace RealAlgebraicSets

open Set Polynomial PolynomialSystems
open scoped Topology

/-- A continuous real root branch of a bivariate equation is smooth
on the open interval where its roots are simple. -/
theorem contDiffOn_one_of_simple_bivariate_roots (p : Polynomial (Polynomial ℝ))
    (r : ℝ → ℝ) {a b : ℝ} (hr : ContinuousOn r (Ioo a b))
    (hroot : ∀ t ∈ Ioo a b, p.evalEval t (r t) = 0)
    (hsimple : ∀ t ∈ Ioo a b, p.derivative.evalEval t (r t) ≠ 0) :
    ContDiffOn ℝ 1 r (Ioo a b) := by
  let S := Ioo a b
  let D (t : ℝ) := -(bivariateDerivativeFirst p).evalEval t (r t) / p.derivative.evalEval t (r t)
  have hD (t : ℝ) (ht : t ∈ S) : HasDerivAt r (D t) t := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    rw [slope_fun_def_field]
    have hlocal : ∀ᶠ u in 𝓝 t, p.evalEval u (r u) = 0 :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) (fun u hu => hroot u hu)
    exact tendsto_slope_simple_algebraic_branch p r ((hr t ht).continuousAt
      (isOpen_Ioo.mem_nhds ht))
      hlocal (hsimple t ht)
  apply (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr
  refine ⟨fun t ht => (hD t ht).differentiableAt.differentiableWithinAt, ?_⟩
  have hcont (Q : Polynomial (Polynomial ℝ)) : ContinuousOn (fun t => Q.evalEval t (r t)) S := by
    intro t ht
    exact (continuousAt_evalEval continuousAt_id
      ((hr t ht).continuousAt (isOpen_Ioo.mem_nhds ht)) Q).continuousWithinAt
  have hcontinuous : ContinuousOn D S :=
    (hcont (bivariateDerivativeFirst p)).neg.div (hcont p.derivative) hsimple
  apply hcontinuous.congr
  intro t ht
  exact (hD t ht).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffOn t ht)

/-- Smoothness of every coordinate gives smoothness in Euclidean space. -/
theorem contDiffOn_euclidean_of_coordinate {k : ℕ} {s : Set ℝ}
    (γ : ℝ → EuclideanSpace ℝ (Fin k))
    (h : ∀ i, ContDiffOn ℝ 1 (fun t => γ t i) s) :
    ContDiffOn ℝ 1 γ s := by
  let e : (Fin k → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toContinuousLinearEquiv
  have hpi : ContDiffOn ℝ 1 (fun t => (γ t).ofLp) s := contDiffOn_pi.mpr h
  exact (e.contDiff.contDiffOn.comp hpi (fun _ _ => mem_univ _))

end RealAlgebraicSets
