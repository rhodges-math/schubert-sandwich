import SchubertSandwich.RealAlgebraicSets.NormalizedPolynomialLift
import SchubertSandwich.RealAlgebraicSets.RoadmapProof.Statement
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Algebra.ConstMulAction

/-! # Quantitative smooth paths in algebraic coordinate boxes -/

namespace RealAlgebraicSets

open Set MvPolynomial
open scoped ENNReal

/-- The continuous, piecewise smooth part of a quantitative algebraic path. -/
structure BoundedSmoothBoxPath {k : ℕ} (S : Set (EuclideanSpace ℝ (Fin k)))
    (start finish : EuclideanSpace ℝ (Fin k)) (bound : ℝ≥0∞) where
  /-- The path on the closed unit interval. -/
  path : ℝ → EuclideanSpace ℝ (Fin k)
  continuousOn : ContinuousOn path (Icc 0 1)
  mapsTo : MapsTo path (Icc 0 1) S
  atZero : path 0 = start
  atOne : path 1 = finish
  length_le : eVariationOn path (Icc 0 1) ≤ bound
  /-- The number of smooth pieces. -/
  pieces : ℕ
  /-- The endpoints of the smooth pieces in increasing order. -/
  knots : Fin (pieces + 1) → ℝ
  knots_strictMono : StrictMono knots
  firstKnot : knots 0 = 0
  lastKnot : knots (Fin.last pieces) = 1
  smooth_on_piece : ∀ i : Fin pieces,
    ContDiffOn ℝ 1 path (Ioo (knots i.castSucc) (knots i.succ))

private theorem zeroSet_scaleVariables {k : ℕ} (p : MvPolynomial (Fin k) ℝ)
    (r : ℝ) (hr : r ≠ 0) :
    algebraicZeroSet (scaleVariables (fun _ => r) p) =
      (Homeomorph.smulOfNeZero r hr : EuclideanSpace ℝ (Fin k) ≃ₜ _) ⁻¹'
        algebraicZeroSet p := by
  ext x
  change eval x.ofLp (scaleVariables (fun _ => r) p) = 0 ↔ eval (r • x).ofLp p = 0
  rw [← aeval_eq_eval, aeval_scaleVariables, aeval_eq_eval]
  rfl

private theorem box_norm_le {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) (hx : ∀ i, |x i| ≤ 1) :
    ‖x‖ ≤ Real.sqrt (max 1 k : ℕ) := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans ?_
  · rw [Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hx i)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast le_max_right 1 k

/-- Scaling the coordinate box to the unit ball invokes the roadmap bound, and scaling back
multiplies path length by at most the square root of the ambient dimension. -/
theorem roadmap_box_path {k degree constant : ℕ}
    (hPath : ∀ (k degree : ℕ) (p : MvPolynomial (Fin k) ℝ),
      p.totalDegree ≤ degree → ∀ (s t : EuclideanSpace ℝ (Fin k)),
        s ∈ algebraicZeroSet p → t ∈ connectedComponentIn (algebraicZeroSet p) s →
        connectedComponentIn (algebraicZeroSet p) s ⊆ Metric.closedBall 0 1 →
        Nonempty (BoundedSmoothPath (connectedComponentIn (algebraicZeroSet p) s)
          s t (roadmapPathBound k degree constant)))
    (p : MvPolynomial (Fin k) ℝ) (hp : p.totalDegree ≤ degree)
    (hbox : ∀ x ∈ algebraicZeroSet p, ∀ i, |(x : EuclideanSpace ℝ (Fin k)) i| ≤ 1)
    {s t : EuclideanSpace ℝ (Fin k)} (hs : s ∈ algebraicZeroSet p)
    (ht : t ∈ connectedComponentIn (algebraicZeroSet p) s) :
    Nonempty (BoundedSmoothBoxPath (connectedComponentIn (algebraicZeroSet p) s)
      s t (ENNReal.ofReal (Real.sqrt (max 1 k : ℕ)) * roadmapPathBound k degree constant)) := by
  let r := Real.sqrt (max 1 k : ℕ)
  have hr : 0 < r := Real.sqrt_pos.2 (by
    exact_mod_cast Nat.zero_lt_succ 0 |>.trans_le (le_max_left 1 k))
  let e : EuclideanSpace ℝ (Fin k) ≃ₜ EuclideanSpace ℝ (Fin k) :=
    Homeomorph.smulOfNeZero r hr.ne'
  let q := scaleVariables (fun _ : Fin k => r) p
  have he : algebraicZeroSet q = e ⁻¹' algebraicZeroSet p := zeroSet_scaleVariables p r hr.ne'
  have he' : e '' algebraicZeroSet q = algebraicZeroSet p := by
    rw [he, Set.image_preimage_eq _ e.surjective]
  have hs' : e.symm s ∈ algebraicZeroSet q := by
    rw [he, mem_preimage, Homeomorph.apply_symm_apply]
    exact hs
  have hcomp : e '' connectedComponentIn (algebraicZeroSet q) (e.symm s) =
      connectedComponentIn (algebraicZeroSet p) s := by
    rw [e.image_connectedComponentIn hs', he', e.apply_symm_apply]
  have ht' : e.symm t ∈ connectedComponentIn (algebraicZeroSet q) (e.symm s) := by
    obtain ⟨y, hy, hey⟩ := hcomp.symm ▸ ht
    rwa [← hey, e.symm_apply_apply]
  have hsmall : algebraicZeroSet q ⊆ Metric.closedBall 0 1 := by
    intro x hx
    have hpre : x ∈ e ⁻¹' algebraicZeroSet p := he ▸ hx
    have hex : e x ∈ algebraicZeroSet p := hpre
    have hnorm := box_norm_le (e x) (hbox _ hex)
    change ‖r • x‖ ≤ r at hnorm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hnorm
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_mul_le_mul_left (by simpa using hnorm) hr
  obtain ⟨γ⟩ := hPath k degree q ((scaleVariables_degree_le _ _).trans hp)
    (e.symm s) (e.symm t) hs' ht' ((connectedComponentIn_subset _ _).trans hsmall)
  let δ (t : ℝ) := r • γ.path t
  have hLip : LipschitzWith ⟨r, hr.le⟩ (fun x : EuclideanSpace ℝ (Fin k) => r • x) := by
    intro x y
    rw [edist_eq_enorm_sub, ← smul_sub, enorm_smul, edist_eq_enorm_sub]
    simp only [Real.enorm_eq_ofReal_abs, abs_of_pos hr, ENNReal.ofReal_eq_coe_nnreal hr.le]
    exact le_rfl
  have hlen := hLip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ γ.path (Icc 0 1))
  have hb : eVariationOn δ (Icc 0 1) ≤ ENNReal.ofReal r * roadmapPathBound k degree constant :=
    hlen.trans (by
      rw [ENNReal.ofReal_eq_coe_nnreal hr.le]
      exact mul_le_mul_of_nonneg_left γ.length_le (by positivity))
  have hc : ContinuousOn (fun _ : ℝ => r) (Icc 0 1) := continuousOn_const
  refine ⟨⟨δ, hc.smul γ.continuousOn, ?_, ?_, ?_, hb, γ.pieces,
    γ.knots, γ.knots_strictMono, γ.firstKnot, γ.lastKnot, ?_⟩⟩
  · intro a ha
    rw [← hcomp]
    exact mem_image_of_mem e (γ.mapsTo ha)
  · change e (γ.path 0) = s
    rw [γ.atZero, e.apply_symm_apply]
  · change e (γ.path 1) = t
    rw [γ.atOne, e.apply_symm_apply]
  · intro i
    exact (γ.smooth_on_piece i).const_smul r

end RealAlgebraicSets
