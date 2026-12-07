import SchubertSandwich.Permanents.ExactlyOneIncidenceEdges

/-! # Summing the exterior incidences by variable pair

Occurrence incidences and unused-variable incidences exhaust one edge at each pair end.
Reindexing their labelled sums therefore retains every contribution exactly once.
-/

noncomputable section

namespace Permanents.ClauseSystem

open scoped Classical BigOperators

variable {variableCount clauseCount occurrenceCount : ℕ}

/-- Sum the original exterior edges by their unique variable-pair labels. -/
theorem sum_pairIncidenceEdge
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (weight : system.OrientationEdge segments → ℕ) :
    (∑ occurrence : Fin occurrenceCount, ∑ side : Bool,
        weight (.inr (.inr (.inl (occurrence, side))))) +
      (∑ var : system.UnusedVariable, ∑ side : Bool,
        weight (.inr (.inr (.inr (var, side))))) =
      ∑ pair : system.VariablePair, ∑ side : Bool,
        weight (system.pairIncidenceEdge segments pair side) := by
  let bySource : Fin occurrenceCount ⊕ system.UnusedVariable → ℕ := fun source =>
    match source with
    | .inl occurrence => ∑ side : Bool, weight (.inr (.inr (.inl (occurrence, side))))
    | .inr var => ∑ side : Bool, weight (.inr (.inr (.inr (var, side))))
  calc
    _ = ∑ source, bySource source := by rw [Fintype.sum_sum_type]
    _ = ∑ pair, bySource ((system.variablePairIncidenceEquiv).symm pair) :=
      (Equiv.sum_comp (system.variablePairIncidenceEquiv).symm bySource).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro pair _
      cases h : (system.variablePairIncidenceEquiv).symm pair <;>
        simp only [bySource, h, pairIncidenceEdge]

/-- Every labelled graph edge is a path edge, a cyclic link, or a unique pair incidence. -/
theorem sum_orientationEdges
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (weight : system.OrientationEdge segments → ℕ) :
    (∑ edge, weight edge) =
      (∑ pair : system.VariablePair, ∑ segment : Fin segments, ∑ parallel : Bool,
        weight (.inl ((pair, segment), parallel))) +
      ((∑ pair : system.VariablePair, weight (.inr (.inl pair))) +
        ∑ pair : system.VariablePair, ∑ side : Bool,
          weight (system.pairIncidenceEdge segments pair side)) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [sum_pairIncidenceEdge]

/-- An exterior incidence ends at a constraint or unused-variable vertex, away from pair ends. -/
theorem pairIncidenceEdge_second_ne_pair
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (pair other : system.VariablePair) (side otherSide : Bool) :
    (system.orientationEndpoints segments (system.pairIncidenceEdge segments pair side)).2 ≠
      .inr (.inl (other, otherSide)) := by
  cases h : (system.variablePairIncidenceEquiv).symm pair <;>
    simp only [pairIncidenceEdge, h, orientationEndpoints, ne_eq, Sum.inl_ne_inr,
      Sum.inr.injEq, Sum.inr_ne_inl, not_false_eq_true]

end Permanents.ClauseSystem
