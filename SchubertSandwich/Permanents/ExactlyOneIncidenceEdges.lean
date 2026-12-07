import SchubertSandwich.Permanents.ExactlyOneDirections

/-! # Reading the unique exterior incidence at a variable pair

The occurrence-or-unused bijection identifies one exterior edge at each end of every pair.
These are the existing labelled constraint or unused-variable edges of the orientation graph.
-/

noncomputable section

namespace Permanents.ClauseSystem

open scoped Classical

variable {variableCount clauseCount occurrenceCount : ℕ}

/-- The occurrence or unused-variable edge incident to the chosen end of a pair. -/
def pairIncidenceEdge (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (segments : ℕ) (pair : system.VariablePair) (side : Bool) : system.OrientationEdge segments :=
  .inr (.inr (match (system.variablePairIncidenceEquiv).symm pair with
    | .inl occurrence => .inl (occurrence, side)
    | .inr var => .inr (var, side)))

/-- At an occurrence pair, the incidence reader returns its labelled occurrence edge. -/
theorem pairIncidenceEdge_occurrence
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (occurrence : Fin occurrenceCount) (side : Bool) :
    system.pairIncidenceEdge segments (system.occurrencePair occurrence) side =
      .inr (.inr (.inl (occurrence, side))) := by
  have h := (system.variablePairIncidenceEquiv).symm_apply_apply (.inl occurrence)
  change (system.variablePairIncidenceEquiv).symm (system.occurrencePair occurrence) = _ at h
  simp only [pairIncidenceEdge, h]

/-- At an unused pair, the incidence reader returns its labelled unused-variable edge. -/
theorem pairIncidenceEdge_unused
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (var : system.UnusedVariable) (side : Bool) :
    system.pairIncidenceEdge segments (system.unusedPair var) side =
      .inr (.inr (.inr (var, side))) := by
  have h := (system.variablePairIncidenceEquiv).symm_apply_apply (.inr var)
  change (system.variablePairIncidenceEquiv).symm (system.unusedPair var) = _ at h
  simp only [pairIncidenceEdge, h]

/-- The first endpoint of the exterior incidence is the specified pair end. -/
theorem pairIncidenceEdge_first
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (pair : system.VariablePair) (side : Bool) :
    (system.orientationEndpoints segments (system.pairIncidenceEdge segments pair side)).1 =
      .inr (.inl (pair, side)) := by
  have h := (system.variablePairIncidenceEquiv).apply_symm_apply pair
  cases hsource : (system.variablePairIncidenceEquiv).symm pair with
  | inl occurrence =>
      rw [hsource] at h
      change system.occurrencePair occurrence = pair at h
      simp only [pairIncidenceEdge, hsource, orientationEndpoints, h]
  | inr var =>
      rw [hsource] at h
      change system.unusedPair var = pair at h
      simp only [pairIncidenceEdge, hsource, orientationEndpoints, h]

/-- The assignment direction on an exterior edge depends only on its pair and side. -/
theorem pairIncidenceEdge_assignment
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (assignment : Fin variableCount → Bool) (pair : system.VariablePair) (side : Bool) :
    system.assignmentOrientation segments assignment (system.pairIncidenceEdge segments pair side) =
      if side then !assignment pair.1 else assignment pair.1 := by
  have h := (system.variablePairIncidenceEquiv).apply_symm_apply pair
  cases hsource : (system.variablePairIncidenceEquiv).symm pair with
  | inl occurrence =>
      rw [hsource] at h
      have hvar : system.var occurrence = pair.1 := congrArg Sigma.fst h
      simp only [pairIncidenceEdge, hsource, assignmentOrientation, hvar]
  | inr var =>
      rw [hsource] at h
      have hvar : var.val = pair.1 := congrArg Sigma.fst h
      simp only [pairIncidenceEdge, hsource, assignmentOrientation, hvar]

end Permanents.ClauseSystem
