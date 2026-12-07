import SchubertSandwich.Permanents.ExactlyOneDirections

/-! # The two targets at each exactly-one constraint

The first constraint vertex counts true literal occurrences, and the second counts false ones.
Their combined indegree is the clause arity, so the first target determines both targets.
-/

noncomputable section

namespace Permanents.ClauseSystem

open scoped Classical BigOperators

variable {variableCount clauseCount occurrenceCount : ℕ}

/-- Exactly one of the two constraint incidences of an occurrence points into its constraint. -/
theorem assignmentOrientation_constraint_sum
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (assignment : Fin variableCount → Bool) (clause : Fin clauseCount) :
    orientationIndegree (system.orientationEndpoints segments)
        (system.assignmentOrientation segments assignment) (.inl (clause, false)) +
      orientationIndegree (system.orientationEndpoints segments)
        (system.assignmentOrientation segments assignment) (.inl (clause, true)) =
      fibreCount system.clause clause := by
  let : DecidableEq (system.OrientationVertex segments) :=
    fun _ _ => Classical.propDecidable _
  rw [orientationIndegree_constraint, orientationIndegree_constraint,
    ← Finset.sum_add_distrib]
  calc
    _ = ∑ occurrence, if system.clause occurrence = clause then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro occurrence _
      cases hs : system.sign occurrence <;>
        cases ha : assignment (system.var occurrence) <;>
        simp [assignmentOrientation, ha]
    _ = fibreCount system.clause clause := by
      simp only [fibreCount, Finset.sum_boole]
      rfl

/-- The constraint targets hold exactly when the assignment satisfies the exactly-one conditions. -/
theorem assignmentOrientation_constraints_iff
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (assignment : Fin variableCount → Bool) :
    (∀ clause side,
      orientationIndegree (system.orientationEndpoints segments)
          (system.assignmentOrientation segments assignment) (.inl (clause, side)) =
        system.orientationTargets segments (.inl (clause, side))) ↔
      system.ExactSatisfies assignment := by
  constructor
  · intro h clause
    simpa only [orientationTargets, Bool.false_eq_true, ↓reduceIte,
      assignmentOrientation_first_constraint] using h clause false
  · intro h clause side
    cases side with
    | false =>
        exact (assignmentOrientation_first_constraint system segments assignment clause).trans
          (h clause)
    | true =>
        have hsum := assignmentOrientation_constraint_sum system segments assignment clause
        have hfirst :=
          (assignmentOrientation_first_constraint system segments assignment clause).trans
            (h clause)
        rw [hfirst] at hsum
        change _ = fibreCount system.clause clause - 1
        omega

end Permanents.ClauseSystem
