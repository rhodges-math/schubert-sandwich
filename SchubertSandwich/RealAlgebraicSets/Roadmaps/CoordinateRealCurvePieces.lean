import SchubertSandwich.RealAlgebraicSets.Roadmaps.CoordinateRealBranch
import Mathlib.Analysis.Normed.Lp.PiLp

/-! # Smooth algebraic pieces of a continuous real curve -/

namespace RealAlgebraicSets

open Set Polynomial PolynomialSystems

/-- A vector curve with bounded coordinate equations is smooth and has
a bounded-degree graph on every interval avoiding finitely many cuts.
All Thom signs describe coordinates of the same given curve. -/
theorem exists_smooth_coordinate_curve_cuts {k D : ℕ} {a b : ℝ}
    (γ : ℝ → EuclideanSpace ℝ (Fin k)) (hγ : ContinuousOn γ (Icc a b))
    (p : Fin k → Polynomial (Polynomial ℝ)) (hp : ∀ i, p i ≠ 0)
    (hdegree : ∀ i, (p i).natDegree ≤ D ∧ (Bivariate.swap (p i)).natDegree ≤ D)
    (hroot : ∀ t ∈ Icc a b, ∀ i, (p i).evalEval t (γ t i) = 0) :
    ∃ B : Set ℝ, B.Finite ∧ B.ncard ≤ k * coordinateBranchCutBound D ∧
      ∀ {l r : ℝ}, l < r → Ioo l r ⊆ Icc a b → Disjoint (Ioo l r) B →
        ContDiffOn ℝ 1 γ (Ioo l r) ∧ CurvePieceGraph (D + D) γ l r := by
  classical
  choose B hfinite hcount hpiece using fun i => exists_signed_coordinate_branch_cuts (p i) (hp i)
    (hdegree i)
  refine ⟨⋃ i, B i, Set.finite_iUnion hfinite, ?_, ?_⟩
  · exact (Set.ncard_iUnion_le_of_fintype B).trans (by
      calc
        _ ≤ ∑ _i : Fin k, coordinateBranchCutBound D := Finset.sum_le_sum (fun i _ => hcount i)
        _ = _ := by simp)
  · intro l r hlr hsub hdisj
    have hcont (i : Fin k) : ContinuousOn (fun t => γ t i) (Ioo l r) :=
      (PiLp.continuous_apply 2 _ i).comp_continuousOn (hγ.mono hsub)
    have hdisj' (i : Fin k) : Disjoint (Ioo l r) (B i) :=
      hdisj.mono_right (Set.subset_iUnion B i)
    choose q σ houter hinner hmap hz hs hdiff using
      fun i => hpiece i hlr (hdisj' i) (fun t => γ t i) (hcont i) (fun t ht => hroot t (hsub ht) i)
    exact ⟨contDiffOn_euclidean_of_coordinate γ hdiff, CurvePieceGraph.of_coordinate_thom_arcs q σ
      houter hinner (fun t ht i => hmap i t ht) (fun t ht i => hz i t ht) (fun t ht i j =>
        hs i t ht j)⟩

end RealAlgebraicSets
