import SchubertSandwich.Permanents.ExactlyOneDegrees
import SchubertSandwich.Permanents.ExactlyOneOrientationSize

/-! # Target bounds and balance after subdivision

Old vertices preserve their incidence degrees and targets, while each new vertex has degree
two and target one. The total target sum equals the number of subdivided labelled edges.
-/

noncomputable section

namespace Permanents.ClauseSystem

open scoped Classical BigOperators

variable {variableCount clauseCount occurrenceCount : ℕ}

/-- The simple bipartite subdivision retains the target and complementary-degree bounds. -/
theorem subdivisionTarget_degree_bounds
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hsegments : 0 < segments)
    (harity : ∀ clause, 1 ≤ fibreCount system.clause clause ∧ fibreCount system.clause clause ≤ 3) :
    ∀ vertex,
      subdivisionTarget (system.orientationTargets segments) vertex ≤ 2 ∧
        subdivisionTarget (system.orientationTargets segments) vertex ≤
          orientationDegree (subdivisionEndpoints (system.orientationEndpoints segments)) vertex ∧
        orientationDegree (subdivisionEndpoints (system.orientationEndpoints segments)) vertex -
          subdivisionTarget (system.orientationTargets segments) vertex ≤ 2 := by
  intro vertex
  cases vertex with
  | inl vertex =>
      have hdegree :
          orientationDegree (subdivisionEndpoints (system.orientationEndpoints segments))
              (.inl vertex) = orientationDegree (system.orientationEndpoints segments) vertex := by
        convert orientationDegree_subdivision_old
          (system.orientationEndpoints segments) vertex using 1
        congr 1
      rw [hdegree]
      exact orientationTarget_degree_bounds system segments hsegments harity vertex
  | inr edge =>
      have hdegree :
          orientationDegree (subdivisionEndpoints (system.orientationEndpoints segments))
              (.inr edge) =
            2 := by
        convert orientationDegree_subdivision_new
          (system.orientationEndpoints segments) edge using 1
        congr 1
      rw [hdegree]
      change (1 : ℕ) ≤ 2 ∧ 1 ≤ 2 ∧ 2 - 1 ≤ 2
      decide

/-- The target sum equals the number of labelled half-edges in the subdivision. -/
theorem subdivisionTargets_sum
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hsegments : 0 < segments) (hnonempty : ∀ clause, 0 < fibreCount system.clause clause) :
    (∑ vertex : system.OrientationVertex segments ⊕ system.OrientationEdge segments,
      subdivisionTarget (system.orientationTargets segments) vertex) =
      Nat.card (system.OrientationEdge segments × Bool) := by
  rw [Fintype.sum_sum_type]
  simp only [subdivisionTarget, Sum.elim_inl, Sum.elim_inr]
  rw [orientationTargets_sum system segments hsegments hnonempty]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool]
  omega

end Permanents.ClauseSystem
