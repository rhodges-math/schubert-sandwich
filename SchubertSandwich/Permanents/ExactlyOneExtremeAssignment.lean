import SchubertSandwich.Permanents.ExactlyOneExtremeBits
import SchubertSandwich.Permanents.ExactlyOneConstraintTargets

/-! # Recovering the unique assignment from an extreme orientation

The cyclic link at rank zero gives a value for every listed variable. Constancy around the
variable cycle and the boundary equations recover every labelled graph direction from it.
-/

noncomputable section

namespace Permanents.ClauseSystem

open scoped Classical

variable {variableCount clauseCount occurrenceCount : ℕ}

/-- Read every variable's value at its cyclic link of rank zero, including unused variables. -/
def extremeAssignment (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (segments : ℕ) (hsegments : 0 < segments)
    (direction : system.ExtremeOrientation segments hsegments) (var : Fin variableCount) : Bool :=
  direction.val.val (.inr (.inl
    ⟨var, ⟨0, lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)⟩⟩))

/-- Every cyclic link of the same variable records the extracted assignment bit. -/
theorem ExtremeOrientation.cyclic_eq_assignment
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hsegments : 0 < segments) (direction : system.ExtremeOrientation segments hsegments)
    (pair : system.VariablePair) :
    direction.val.val (.inr (.inl pair)) =
      system.extremeAssignment segments hsegments direction pair.1 := by
  rcases pair with ⟨var, rank⟩
  let first : system.VariablePair :=
    ⟨var, ⟨0, lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)⟩⟩
  have hiterate : ∀ steps,
      direction.val.val (.inr (.inl ((system.nextVariablePair)^[steps] first))) =
        direction.val.val (.inr (.inl first)) := by
    intro steps
    induction steps with
    | zero => rfl
    | succ steps ih =>
        rw [Function.iterate_succ_apply', ExtremeOrientation.next_cyclic_bit]
        exact ih
  have h := hiterate rank.val
  rw [nextVariablePair_iterate_zero system var rank.val rank.isLt] at h
  exact h

/-- Every segment on an extreme path has both bits opposite to its variable's cyclic link. -/
theorem ExtremeOrientation.path_bits
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hsegments : 0 < segments) (direction : system.ExtremeOrientation segments hsegments)
    (pair : system.VariablePair) (segment : Fin segments) :
    direction.val.val (.inl ((pair, segment), false)) =
        !direction.val.val (.inr (.inl pair)) ∧
      direction.val.val (.inl ((pair, segment), true)) =
        !direction.val.val (.inr (.inl pair)) := by
  let first : Fin segments := ⟨0, hsegments⟩
  have hcount := (ExactOrientation.uniformPathCounts system segments hsegments direction.val)
    pair segment first
  change forwardCount
      (direction.val.val (.inl ((pair, segment), false)),
        direction.val.val (.inl ((pair, segment), true))) =
    forwardCount
      (direction.val.val (.inl ((pair, first), false)),
        direction.val.val (.inl ((pair, first), true))) at hcount
  have hfirst := ExtremeOrientation.first_bits system segments hsegments direction pair
  rw [hfirst.1, hfirst.2.1] at hcount
  cases hf : direction.val.val (.inl ((pair, segment), false)) <;>
    cases ht : direction.val.val (.inl ((pair, segment), true)) <;>
    cases hc : direction.val.val (.inr (.inl pair)) <;> simp_all [forwardCount]

/-- An extreme orientation is exactly the labelled orientation of its extracted assignment. -/
theorem ExtremeOrientation.eq_assignmentOrientation
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hsegments : 0 < segments) (direction : system.ExtremeOrientation segments hsegments) :
    direction.val.val = system.assignmentOrientation segments
      (system.extremeAssignment segments hsegments direction) := by
  funext edge
  rcases edge with ⟨⟨pair, segment⟩, parallel⟩ | (pair | (⟨occurrence, side⟩ | ⟨var, side⟩))
  · have h := ExtremeOrientation.path_bits system segments hsegments direction pair segment
    rw [ExtremeOrientation.cyclic_eq_assignment] at h
    cases parallel
    · exact h.1
    · exact h.2
  · exact ExtremeOrientation.cyclic_eq_assignment system segments hsegments direction pair
  · cases side with
    | false =>
        have h := (ExtremeOrientation.first_bits system segments hsegments direction
          (system.occurrencePair occurrence)).2.2
        rw [pairIncidenceEdge_occurrence, ExtremeOrientation.cyclic_eq_assignment] at h
        exact h
    | true =>
        have h := (ExtremeOrientation.last_bits system segments hsegments direction
          (system.occurrencePair occurrence)).2
        rw [pairIncidenceEdge_occurrence, ExtremeOrientation.cyclic_eq_assignment] at h
        exact h
  · cases side with
    | false =>
        have h := (ExtremeOrientation.first_bits system segments hsegments direction
          (system.unusedPair var)).2.2
        rw [pairIncidenceEdge_unused, ExtremeOrientation.cyclic_eq_assignment] at h
        exact h
    | true =>
        have h := (ExtremeOrientation.last_bits system segments hsegments direction
          (system.unusedPair var)).2
        rw [pairIncidenceEdge_unused, ExtremeOrientation.cyclic_eq_assignment] at h
        exact h

/-- The graph's constraint targets make the recovered assignment exactly-one satisfying. -/
theorem ExtremeOrientation.assignment_satisfies
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hsegments : 0 < segments) (direction : system.ExtremeOrientation segments hsegments) :
    system.ExactSatisfies (system.extremeAssignment segments hsegments direction) := by
  apply (assignmentOrientation_constraints_iff system segments _).mp
  intro clause side
  rw [← ExtremeOrientation.eq_assignmentOrientation system segments hsegments direction]
  exact direction.val.property (.inl (clause, side))

end Permanents.ClauseSystem
