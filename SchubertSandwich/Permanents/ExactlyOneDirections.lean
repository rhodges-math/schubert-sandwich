import SchubertSandwich.Permanents.ExactlyOnePathVertices
import SchubertSandwich.Permanents.ExactlyOnePairCycle

/-! # Directions determined by a Boolean variable assignment

The two doubled-path directions agree, and the exterior directions at A encode the variable
value. At the first constraint vertex the incoming incidences are exactly the true literals.
-/

noncomputable section

namespace Permanents.ClauseSystem

open scoped Classical BigOperators

variable {variableCount clauseCount occurrenceCount : ℕ}

/-- The extreme doubled-path and exterior directions prescribed by a full variable assignment. -/
def assignmentOrientation (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (segments : ℕ) (assignment : Fin variableCount → Bool) : system.OrientationEdge segments → Bool
  | .inl ((pair, _), _) => !assignment pair.1
  | .inr (.inl pair) => assignment pair.1
  | .inr (.inr (.inl (occurrence, side))) =>
      if side then !assignment (system.var occurrence) else assignment (system.var occurrence)
  | .inr (.inr (.inr (var, side))) => if side then !assignment var.val else assignment var.val

/-- A constraint receives one incidence per occurrence, with the sign choosing which pair end. -/
theorem orientationIndegree_constraint
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (direction : system.OrientationEdge segments → Bool) (clause : Fin clauseCount) (side : Bool) :
    orientationIndegree (system.orientationEndpoints segments) direction (.inl (clause, side)) =
      ∑ occurrence, if system.clause occurrence = clause then
        (direction (.inr (.inr (.inl (occurrence,
          if system.sign occurrence then side else !side))))).toNat else 0 := by
  let : DecidableEq (system.OrientationVertex segments) :=
    fun _ _ => Classical.propDecidable _
  have hdouble : ∀ edge : (system.VariablePair × Fin segments) × Bool,
      (if orientationDestination (system.orientationEndpoints segments) direction (.inl edge) =
        .inl (clause, side) then 1 else 0) = (0 : ℕ) := by
    rintro ⟨⟨pair, segment⟩, parallel⟩
    cases h : direction (.inl ((pair, segment), parallel)) <;>
      simp [orientationDestination, h, orientationEndpoints,
        orientationPathVertex_ne_constraint]
  have hcycle : ∀ pair : system.VariablePair,
      (if orientationDestination (system.orientationEndpoints segments) direction
          (.inr (.inl pair)) =
        .inl (clause, side) then 1 else 0) = (0 : ℕ) := by
    intro pair
    cases h : direction (.inr (.inl pair)) <;>
      simp [orientationDestination, h, orientationEndpoints]
  have hunused : ∀ job : system.UnusedVariable × Bool,
      (if orientationDestination (system.orientationEndpoints segments) direction
        (.inr (.inr (.inr job))) = .inl (clause, side) then 1 else 0) = (0 : ℕ) := by
    rintro ⟨var, endpoint⟩
    cases h : direction (.inr (.inr (.inr (var, endpoint)))) <;>
      simp [orientationDestination, h, orientationEndpoints]
  unfold orientationIndegree
  simp only [Fintype.sum_sum_type]
  simp only [hdouble, hcycle, hunused, Finset.sum_const_zero, Nat.add_zero, Nat.zero_add]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro occurrence _
  rw [Fintype.sum_bool]
  cases hs : system.sign occurrence <;> cases side <;>
    cases ht : direction (.inr (.inr (.inl (occurrence, true)))) <;>
    cases hf : direction (.inr (.inr (.inl (occurrence, false)))) <;>
    by_cases hc : system.clause occurrence = clause <;>
    simp [orientationDestination, orientationEndpoints, hs, ht, hf, hc]

/-- The first constraint indegree is the number of its true literal occurrences. -/
theorem assignmentOrientation_first_constraint
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (assignment : Fin variableCount → Bool) (clause : Fin clauseCount) :
    orientationIndegree (system.orientationEndpoints segments)
      (system.assignmentOrientation segments assignment) (.inl (clause, false)) =
        ∑ occurrence, if system.clause occurrence = clause ∧
          assignment (system.var occurrence) = system.sign occurrence then 1 else 0 := by
  rw [orientationIndegree_constraint]
  apply Finset.sum_congr rfl
  intro occurrence _
  cases hs : system.sign occurrence <;> cases ha : assignment (system.var occurrence) <;>
    simp [assignmentOrientation, ha]

end Permanents.ClauseSystem
