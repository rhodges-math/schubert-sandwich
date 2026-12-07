import SchubertSandwich.Permanents.ExactlyOneFirstIndegree

/-! # The indegree at the last end of a variable pair

The last doubled segment, the cyclic link from the previous pair, and the exterior incidence
are precisely the edges that can point into a B endpoint.
-/

noncomputable section

namespace Permanents.ClauseSystem

open scoped Classical BigOperators

variable {variableCount clauseCount occurrenceCount : ℕ}

/-- Equality to a B endpoint fixes the pair and the last path level. -/
theorem orientationPathVertex_eq_last_iff
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hsegments : 0 < segments) (other pair : system.VariablePair)
    (position : Fin (segments + 1)) :
    system.orientationPathVertex segments other position = .inr (.inl (pair, true)) ↔
      other = pair ∧ position.val = segments := by
  rw [← orientationPathVertex_last system segments hsegments pair, orientationPathVertex_eq_iff]
  simp only [Fin.ext_iff, Fin.val_last]

/-- The indegree at a B endpoint is the sum of its four incoming bits. -/
theorem orientationIndegree_last
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hsegments : 0 < segments) (direction : system.OrientationEdge segments → Bool)
    (pair : system.VariablePair) :
    orientationIndegree (system.orientationEndpoints segments) direction
        (.inr (.inl (pair, true))) =
      (direction (.inl ((pair, ⟨segments - 1, Nat.sub_lt hsegments (by decide)⟩), false))).toNat +
      (direction (.inl ((pair, ⟨segments - 1, Nat.sub_lt hsegments (by decide)⟩), true))).toNat +
      (direction (.inr (.inl (system.previousVariablePair pair)))).toNat +
      (!(direction (system.pairIncidenceEdge segments pair true))).toNat := by
  let : DecidableEq (system.OrientationVertex segments) :=
    fun _ _ => Classical.propDecidable _
  let last : Fin segments := ⟨segments - 1, Nat.sub_lt hsegments (by decide)⟩
  have hsource (other : system.VariablePair) (segment : Fin segments) :
      system.orientationPathVertex segments other ⟨segment.val, by omega⟩ ≠
        .inr (.inl (pair, true)) := by
    intro h
    have hv :=
      ((orientationPathVertex_eq_last_iff system segments hsegments other pair _).mp h).2
    change segment.val = segments at hv
    exact (ne_of_lt segment.isLt) hv
  have htarget (other : system.VariablePair) (segment : Fin segments) :
      system.orientationPathVertex segments other ⟨segment.val + 1, by omega⟩ =
        .inr (.inl (pair, true)) ↔ other = pair ∧ segment = last := by
    rw [orientationPathVertex_eq_last_iff system segments hsegments]
    simp only [Fin.ext_iff]
    change (other = pair ∧ segment.val + 1 = segments) ↔
      other = pair ∧ segment.val = segments - 1
    constructor
    · rintro ⟨hpair, hlevel⟩
      exact ⟨hpair, by omega⟩
    · rintro ⟨hpair, hlevel⟩
      exact ⟨hpair, by omega⟩
  have hpath (other : system.VariablePair) (segment : Fin segments) (parallel : Bool) :
      (if orientationDestination (system.orientationEndpoints segments) direction
          (.inl ((other, segment), parallel)) = .inr (.inl (pair, true)) then (1 : ℕ) else 0) =
        if other = pair ∧ segment = last then
          (direction (.inl ((other, segment), parallel))).toNat else 0 := by
    cases h : direction (.inl ((other, segment), parallel)) <;>
      simp only [orientationDestination, h, orientationEndpoints, Bool.false_eq_true,
        ↓reduceIte, hsource, htarget, Bool.toNat_true, Bool.toNat_false, ite_self]
  have hprevious (other : system.VariablePair) :
      system.nextVariablePair other = pair ↔ other = system.previousVariablePair pair := by
    change system.variablePairCycle other = pair ↔ other = (system.variablePairCycle).symm pair
    exact (system.variablePairCycle).eq_symm_apply.symm
  have hcycle (other : system.VariablePair) :
      (if orientationDestination (system.orientationEndpoints segments) direction
          (.inr (.inl other)) =
          .inr (.inl (pair, true)) then (1 : ℕ) else 0) =
        if other = system.previousVariablePair pair then
          (direction (.inr (.inl other))).toNat else 0 := by
    cases h : direction (.inr (.inl other)) <;>
      simp [orientationDestination, h, orientationEndpoints, hprevious]
  have hexterior (other : system.VariablePair) (side : Bool) :
      (if orientationDestination (system.orientationEndpoints segments) direction
          (system.pairIncidenceEdge segments other side) = .inr (.inl (pair, true)) then
        (1 : ℕ) else 0) =
      if other = pair ∧ side = true then
        (!(direction (system.pairIncidenceEdge segments other side))).toNat else 0 := by
    cases h : direction (system.pairIncidenceEdge segments other side) <;>
      simp [orientationDestination, h, pairIncidenceEdge_first, pairIncidenceEdge_second_ne_pair]
  rw [orientationIndegree, sum_orientationEdges]
  simp only [hpath, hcycle, hexterior]
  simp only [ite_and, Finset.sum_ite_irrel, Fintype.sum_bool,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  dsimp only [last]
  omega

end Permanents.ClauseSystem
