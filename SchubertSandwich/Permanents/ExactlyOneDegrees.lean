import SchubertSandwich.Permanents.OrientationDegrees
import SchubertSandwich.Permanents.ExactlyOneAssignmentTargets

/-! # Degree and target bounds for the exactly-one graph

Pair ends and internal path vertices have degree four, constraints have their clause arity,
and unused-variable vertices have degree two. Their targets and complementary degrees are at
most two when constraint arities lie between one and three.
-/

noncomputable section

namespace Permanents.ClauseSystem

open scoped Classical

variable {variableCount clauseCount occurrenceCount : ℕ}

/-- An A endpoint has its two parallel edges and two exterior incidences. -/
theorem orientationDegree_first
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hsegments : 0 < segments) (pair : system.VariablePair) :
    orientationDegree (system.orientationEndpoints segments) (.inr (.inl (pair, false))) = 4 := by
  rw [orientationDegree_eq_indegrees,
    orientationIndegree_first system segments hsegments,
    orientationIndegree_first system segments hsegments]
  decide

/-- A B endpoint has its two parallel edges and two exterior incidences. -/
theorem orientationDegree_last
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hsegments : 0 < segments) (pair : system.VariablePair) :
    orientationDegree (system.orientationEndpoints segments) (.inr (.inl (pair, true))) = 4 := by
  rw [orientationDegree_eq_indegrees,
    orientationIndegree_last system segments hsegments,
    orientationIndegree_last system segments hsegments]
  decide

/-- Each internal path vertex joins two doubled segments. -/
theorem orientationDegree_internal
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (pair : system.VariablePair) (level : Fin (segments - 1)) :
    orientationDegree (system.orientationEndpoints segments) (.inr (.inr (.inl (pair, level)))) =
      4 := by
  rw [orientationDegree_eq_indegrees, orientationIndegree_internal, orientationIndegree_internal]
  decide

/-- Each side of a constraint has one incident edge for each literal occurrence in that clause. -/
theorem orientationDegree_constraint
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (clause : Fin clauseCount) (side : Bool) :
    orientationDegree (system.orientationEndpoints segments) (.inl (clause, side)) =
      fibreCount system.clause clause := by
  rw [orientationDegree_eq_indegrees,
    orientationIndegree_constraint, orientationIndegree_constraint]
  simp only [Bool.toNat_false, Bool.toNat_true, ite_self, Finset.sum_const_zero,
    Nat.zero_add, Finset.sum_boole, fibreCount]
  rfl

/-- The retained unused-variable vertex has exactly its two exterior incidences. -/
theorem orientationDegree_unused
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (var : system.UnusedVariable) :
    orientationDegree (system.orientationEndpoints segments) (.inr (.inr (.inr var))) = 2 := by
  rw [orientationDegree_eq_indegrees, orientationIndegree_unused, orientationIndegree_unused]
  decide

/-- At every vertex both its target and its complementary degree are at most two. -/
theorem orientationTarget_degree_bounds
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hsegments : 0 < segments)
    (harity : ∀ clause, 1 ≤ fibreCount system.clause clause ∧ fibreCount system.clause clause ≤ 3) :
    ∀ vertex,
      system.orientationTargets segments vertex ≤ 2 ∧
        system.orientationTargets segments vertex ≤
          orientationDegree (system.orientationEndpoints segments) vertex ∧
          orientationDegree (system.orientationEndpoints segments) vertex -
            system.orientationTargets segments vertex ≤ 2 := by
  rintro (⟨clause, side⟩ | (⟨pair, side⟩ | (⟨pair, level⟩ | var)))
  · rw [orientationDegree_constraint]
    have h := harity clause
    cases side <;> simp only [orientationTargets, Bool.false_eq_true, ↓reduceIte] <;> omega
  · cases side
    · rw [orientationDegree_first system segments hsegments]
      change (2 : ℕ) ≤ 2 ∧ 2 ≤ 4 ∧ 4 - 2 ≤ 2
      decide
    · rw [orientationDegree_last system segments hsegments]
      change (2 : ℕ) ≤ 2 ∧ 2 ≤ 4 ∧ 4 - 2 ≤ 2
      decide
  · rw [orientationDegree_internal]
    change (2 : ℕ) ≤ 2 ∧ 2 ≤ 4 ∧ 4 - 2 ≤ 2
    decide
  · rw [orientationDegree_unused]
    change (1 : ℕ) ≤ 2 ∧ 1 ≤ 2 ∧ 2 - 1 ≤ 2
    decide

end Permanents.ClauseSystem
