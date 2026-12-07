import SchubertSandwich.Permanents.ExactlyOneLastIndegree
import SchubertSandwich.Permanents.ExactlyOneInternalLevels

/-! # The forced bits of an extreme orientation

When no path has one forward edge per segment, its directions are all forward or all backward.
The target-two equations force the exterior bits and propagate the same variable value around
the cyclic list of occurrence pairs.
-/

noncomputable section

namespace Permanents.ClauseSystem

open scoped Classical

variable {variableCount clauseCount occurrenceCount : ℕ}

/-- Target orientations with only the two extreme forward counts on nonempty paths. -/
abbrev ExtremeOrientation (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (segments : ℕ) (hsegments : 0 < segments) :=
  {direction : system.ExactOrientation segments // ∀ pair,
    forwardCount
      (direction.val (.inl ((pair, ⟨0, hsegments⟩), false)),
        direction.val (.inl ((pair, ⟨0, hsegments⟩), true))) ≠ 1}

/-- At A both path bits oppose the cyclic bit, and the exterior incidence has the cyclic bit. -/
theorem ExtremeOrientation.first_bits
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hsegments : 0 < segments) (direction : system.ExtremeOrientation segments hsegments)
    (pair : system.VariablePair) :
    direction.val.val (.inl ((pair, ⟨0, hsegments⟩), false)) =
        !direction.val.val (.inr (.inl pair)) ∧
      direction.val.val (.inl ((pair, ⟨0, hsegments⟩), true)) =
        !direction.val.val (.inr (.inl pair)) ∧
      direction.val.val (system.pairIncidenceEdge segments pair false) =
        direction.val.val (.inr (.inl pair)) := by
  have hextreme := direction.property pair
  have htarget := direction.val.property (.inr (.inl (pair, false)))
  rw [orientationIndegree_first system segments hsegments] at htarget
  change _ = 2 at htarget
  cases hf : direction.val.val (.inl ((pair, ⟨0, hsegments⟩), false)) <;>
    cases ht : direction.val.val (.inl ((pair, ⟨0, hsegments⟩), true)) <;>
    cases hc : direction.val.val (.inr (.inl pair)) <;>
    cases he : direction.val.val (system.pairIncidenceEdge segments pair false) <;>
    simp_all [forwardCount]

/-- The B equation forces the previous cyclic bit to agree and reverses the exterior bit. -/
theorem ExtremeOrientation.last_bits
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hsegments : 0 < segments) (direction : system.ExtremeOrientation segments hsegments)
    (pair : system.VariablePair) :
    direction.val.val (.inr (.inl (system.previousVariablePair pair))) =
        direction.val.val (.inr (.inl pair)) ∧
      direction.val.val (system.pairIncidenceEdge segments pair true) =
        !direction.val.val (.inr (.inl pair)) := by
  let last : Fin segments := ⟨segments - 1, Nat.sub_lt hsegments (by decide)⟩
  let first : Fin segments := ⟨0, hsegments⟩
  have hcount := (ExactOrientation.uniformPathCounts system segments hsegments direction.val)
    pair last first
  change forwardCount
      (direction.val.val (.inl ((pair, last), false)),
        direction.val.val (.inl ((pair, last), true))) =
    forwardCount
      (direction.val.val (.inl ((pair, first), false)),
        direction.val.val (.inl ((pair, first), true))) at hcount
  have hfirst := ExtremeOrientation.first_bits system segments hsegments direction pair
  rw [hfirst.1, hfirst.2.1] at hcount
  have htarget := direction.val.property (.inr (.inl (pair, true)))
  rw [orientationIndegree_last system segments hsegments] at htarget
  change (direction.val.val (.inl ((pair, last), false))).toNat +
      (direction.val.val (.inl ((pair, last), true))).toNat +
      (direction.val.val (.inr (.inl (system.previousVariablePair pair)))).toNat +
      (!(direction.val.val (system.pairIncidenceEdge segments pair true))).toNat = 2 at htarget
  cases hf : direction.val.val (.inl ((pair, last), false)) <;>
    cases ht : direction.val.val (.inl ((pair, last), true)) <;>
    cases hc : direction.val.val (.inr (.inl pair)) <;>
    cases hp : direction.val.val (.inr (.inl (system.previousVariablePair pair))) <;>
    cases he : direction.val.val (system.pairIncidenceEdge segments pair true) <;>
    simp_all [forwardCount]

/-- The truth value recorded by the cyclic link is constant at successive variable pairs. -/
theorem ExtremeOrientation.next_cyclic_bit
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hsegments : 0 < segments) (direction : system.ExtremeOrientation segments hsegments)
    (pair : system.VariablePair) :
    direction.val.val (.inr (.inl (system.nextVariablePair pair))) =
      direction.val.val (.inr (.inl pair)) := by
  have h := (ExtremeOrientation.last_bits system segments hsegments direction
    (system.nextVariablePair pair)).1
  have hprevious : system.previousVariablePair (system.nextVariablePair pair) = pair :=
    (system.variablePairCycle).symm_apply_apply pair
  rw [hprevious] at h
  exact h.symm

end Permanents.ClauseSystem
