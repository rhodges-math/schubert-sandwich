import SchubertSandwich.Permanents.ExactlyOneExtremeAssignment
import SchubertSandwich.Permanents.ExactlyOneUnusedIndegree

/-! # Satisfying assignments give exactly the extreme target orientations

The canonical assignment directions meet the pair and internal targets automatically.
The constraint targets are exactly the exactly-one equations, giving a full labelled bijection.
-/

noncomputable section

namespace Permanents.ClauseSystem

open scoped Classical

variable {variableCount clauseCount occurrenceCount : ℕ}

/-- A satisfying assignment realizes every target of the complete orientation graph. -/
theorem assignmentOrientation_targets
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hsegments : 0 < segments) (assignment : Fin variableCount → Bool)
    (hsatisfies : system.ExactSatisfies assignment) :
    ∀ vertex, orientationIndegree (system.orientationEndpoints segments)
      (system.assignmentOrientation segments assignment) vertex =
        system.orientationTargets segments vertex := by
  rintro (⟨clause, side⟩ | (⟨pair, side⟩ | (⟨pair, level⟩ | var)))
  · exact (assignmentOrientation_constraints_iff system segments assignment).mpr
      hsatisfies clause side
  · change _ = 2
    cases side with
    | false =>
        rw [orientationIndegree_first system segments hsegments, pairIncidenceEdge_assignment]
        cases h : assignment pair.1 <;> simp [assignmentOrientation, h]
    | true =>
        rw [orientationIndegree_last system segments hsegments, pairIncidenceEdge_assignment]
        cases h : assignment pair.1 <;>
          simp [assignmentOrientation, previousVariablePair, h]
  · change _ = 2
    rw [orientationIndegree_internal]
    cases h : assignment pair.1 <;> simp [assignmentOrientation, h]
  · change _ = 1
    rw [orientationIndegree_unused]
    cases h : assignment var.val <;> simp [assignmentOrientation, h]

/-- The assignment directions on every doubled path have one of the two extreme counts. -/
theorem assignmentOrientation_extreme
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hsegments : 0 < segments) (assignment : Fin variableCount → Bool)
    (pair : system.VariablePair) :
    forwardCount
      (system.assignmentOrientation segments assignment (.inl ((pair, ⟨0, hsegments⟩), false)),
        system.assignmentOrientation segments assignment
          (.inl ((pair, ⟨0, hsegments⟩), true))) ≠ 1 := by
  cases h : assignment pair.1 <;> simp [assignmentOrientation, forwardCount, h]

/-- Extend a satisfying assignment to its unique extreme target orientation. -/
def assignmentExtremeOrientation
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hsegments : 0 < segments)
    (assignment : {assignment : Fin variableCount → Bool // system.ExactSatisfies assignment}) :
    system.ExtremeOrientation segments hsegments :=
  ⟨⟨system.assignmentOrientation segments assignment.val,
      assignmentOrientation_targets system segments hsegments assignment.val assignment.property⟩,
    assignmentOrientation_extreme system segments hsegments assignment.val⟩

/-- Satisfying assignments and extreme labelled target orientations are inverse descriptions. -/
def exactAssignmentOrientationEquiv
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hsegments : 0 < segments) :
    {assignment : Fin variableCount → Bool // system.ExactSatisfies assignment} ≃
      system.ExtremeOrientation segments hsegments where
  toFun := assignmentExtremeOrientation system segments hsegments
  invFun direction := ⟨system.extremeAssignment segments hsegments direction,
    ExtremeOrientation.assignment_satisfies system segments hsegments direction⟩
  left_inv assignment := by
    apply Subtype.ext
    funext var
    rfl
  right_inv direction := by
    apply Subtype.ext
    apply Subtype.ext
    exact (ExtremeOrientation.eq_assignmentOrientation system segments hsegments direction).symm

end Permanents.ClauseSystem
