import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Patching tangent fields on a compact set

The constraints on a regular lift are affine and hence convex. A smooth
selection on the compact set can be required to vanish off a bounded
neighborhood, making its derivative bounded and its flow Lipschitz.
-/

namespace RealAlgebraicSets

open Set
open scoped Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Local smooth selections of convex constraints along a compact set
can be patched into a globally Lipschitz field of compact support. -/
theorem exists_compact_lipschitz_selection {S : Set E} (hS : IsCompact S)
    (T : E → Set E) (hT : ∀ x ∈ S, Convex ℝ (T x))
    (hlocal : ∀ x ∈ S, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ v : E → E,
      ContDiffOn ℝ 1 v U ∧ ∀ y ∈ U ∩ S, v y ∈ T y) :
    ∃ v : E → E, ContDiff ℝ 1 v ∧ HasCompactSupport v ∧
      (∃ K, LipschitzWith K v) ∧ ∀ x ∈ S, v x ∈ T x := by
  classical
  obtain ⟨r, hr⟩ := hS.isBounded.subset_ball 0
  let B : Set E := Metric.ball 0 r
  let C (x : E) : Set E := if x ∈ S then T x else if x ∈ B then univ else {0}
  have hC (x : E) : Convex ℝ (C x) := by
    by_cases hx : x ∈ S
    · simpa [C, hx] using hT x hx
    · by_cases hb : x ∈ B
      · simp [C, hx, hb, convex_univ]
      · simp [C, hx, hb, convex_singleton]
  have hloc (x : E) : ∃ U ∈ 𝓝 x, ∃ v : E → E,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 v U ∧ ∀ y ∈ U, v y ∈ C y := by
    by_cases hx : x ∈ S
    · obtain ⟨U, hU, hxU, v, hv, hmem⟩ := hlocal x hx
      refine ⟨U ∩ B, (hU.inter Metric.isOpen_ball).mem_nhds ⟨hxU, hr hx⟩,
        v, (hv.mono inter_subset_left).contMDiffOn, ?_⟩
      intro y hy
      by_cases hyS : y ∈ S
      · simpa [C, hyS] using hmem y ⟨hy.1, hyS⟩
      · simp [C, hyS, hy.2]
    · refine ⟨Sᶜ, hS.isClosed.isOpen_compl.mem_nhds hx, fun _ => 0, contMDiffOn_const, ?_⟩
      intro y hy
      by_cases hyB : y ∈ B <;> simp [C, show y ∉ S from hy, hyB]
  obtain ⟨v, hv⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, E) hC hloc
  have hdiff : ContDiff ℝ 1 v := v.contMDiff.contDiff
  have hsupp : HasCompactSupport v := by
    have hsub : Function.support v ⊆ Metric.closedBall (0 : E) r := by
      intro x hx
      by_contra hball
      have hb : x ∉ B := fun h => hball (Metric.ball_subset_closedBall h)
      have hxS : x ∉ S := fun h => hb (hr h)
      exact hx (by simpa [C, hxS, hb] using hv x)
    exact (isCompact_closedBall (0 : E) r).of_isClosed_subset isClosed_closure
      (closure_minimal hsub Metric.isClosed_closedBall)
  refine ⟨v, hdiff, hsupp, hdiff.lipschitzWith_of_hasCompactSupport hsupp (by simp), ?_⟩
  intro x hx
  simpa [C, hx] using hv x

end RealAlgebraicSets
