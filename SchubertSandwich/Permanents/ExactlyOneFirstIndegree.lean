import SchubertSandwich.Permanents.ExactlyOneIncidenceSum

/-! # The indegree at the first end of a variable pair

Only the first doubled segment, the cyclic link and the pair's exterior incidence can point
into its A endpoint. Their four labelled bits determine its target-two equation.
-/

noncomputable section

namespace Permanents.ClauseSystem

open scoped Classical BigOperators

variable {variableCount clauseCount occurrenceCount : ℕ}

/-- Equality to an A endpoint fixes both the pair and level zero. -/
theorem orientationPathVertex_eq_first_iff
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (other pair : system.VariablePair) (position : Fin (segments + 1)) :
    system.orientationPathVertex segments other position = .inr (.inl (pair, false)) ↔
      other = pair ∧ position.val = 0 := by
  rw [← orientationPathVertex_zero system segments pair, orientationPathVertex_eq_iff]
  simp only [Fin.ext_iff, Fin.val_zero]

/-- The indegree at an A endpoint is the sum of its four incoming bits. -/
theorem orientationIndegree_first
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hsegments : 0 < segments) (direction : system.OrientationEdge segments → Bool)
    (pair : system.VariablePair) :
    orientationIndegree (system.orientationEndpoints segments) direction
        (.inr (.inl (pair, false))) =
      (!(direction (.inl ((pair, ⟨0, hsegments⟩), false)))).toNat +
      (!(direction (.inl ((pair, ⟨0, hsegments⟩), true)))).toNat +
      (!(direction (.inr (.inl pair)))).toNat +
      (!(direction (system.pairIncidenceEdge segments pair false))).toNat := by
  let : DecidableEq (system.OrientationVertex segments) :=
    fun _ _ => Classical.propDecidable _
  have hsource (other : system.VariablePair) (segment : Fin segments) :
      system.orientationPathVertex segments other ⟨segment.val, by omega⟩ =
        .inr (.inl (pair, false)) ↔
      other = pair ∧ segment = (⟨0, hsegments⟩ : Fin segments) := by
    rw [orientationPathVertex_eq_first_iff]
    simp only [Fin.ext_iff]
  have htarget (other : system.VariablePair) (segment : Fin segments) :
      system.orientationPathVertex segments other ⟨segment.val + 1, by omega⟩ ≠
        .inr (.inl (pair, false)) := by
    intro h
    have hv := ((orientationPathVertex_eq_first_iff system segments other pair _).mp h).2
    change segment.val + 1 = 0 at hv
    exact Nat.add_one_ne_zero _ hv
  have hpath (other : system.VariablePair) (segment : Fin segments) (parallel : Bool) :
      (if orientationDestination (system.orientationEndpoints segments) direction
          (.inl ((other, segment), parallel)) = .inr (.inl (pair, false)) then (1 : ℕ) else 0) =
        if other = pair ∧ segment = (⟨0, hsegments⟩ : Fin segments) then
          (!(direction (.inl ((other, segment), parallel)))).toNat else 0 := by
    cases h : direction (.inl ((other, segment), parallel)) <;>
      simp only [orientationDestination, h, orientationEndpoints, Bool.false_eq_true,
        ↓reduceIte, hsource, htarget, Bool.not_false, Bool.not_true,
        Bool.toNat_true, Bool.toNat_false, ite_self]
  have hcycle (other : system.VariablePair) :
      (if orientationDestination (system.orientationEndpoints segments) direction
          (.inr (.inl other)) =
          .inr (.inl (pair, false)) then (1 : ℕ) else 0) =
        if other = pair then (!(direction (.inr (.inl other)))).toNat else 0 := by
    cases h : direction (.inr (.inl other)) <;>
      simp [orientationDestination, h, orientationEndpoints]
  have hexterior (other : system.VariablePair) (side : Bool) :
      (if orientationDestination (system.orientationEndpoints segments) direction
          (system.pairIncidenceEdge segments other side) = .inr (.inl (pair, false)) then
        (1 : ℕ) else 0) =
      if other = pair ∧ side = false then
        (!(direction (system.pairIncidenceEdge segments other side))).toNat else 0 := by
    cases h : direction (system.pairIncidenceEdge segments other side) <;>
      simp [orientationDestination, h, pairIncidenceEdge_first, pairIncidenceEdge_second_ne_pair]
  rw [orientationIndegree, sum_orientationEdges]
  simp only [hpath, hcycle, hexterior]
  simp only [ite_and, Finset.sum_ite_irrel, Fintype.sum_bool,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  omega

end Permanents.ClauseSystem
