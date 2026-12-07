import SchubertSandwich.Permanents.ExactlyOneDirections

/-! # The target-one vertex for an unused variable

Only its two labelled exterior incidences can enter an unused-variable vertex.
Their complementary assignment directions give its target one without fixing the variable.
-/

noncomputable section

namespace Permanents.ClauseSystem

open scoped Classical BigOperators

variable {variableCount clauseCount occurrenceCount : ℕ}

/-- A path endpoint or internal vertex is never an unused-variable vertex. -/
theorem orientationPathVertex_ne_unused
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (pair : system.VariablePair) (position : Fin (segments + 1)) (var : system.UnusedVariable) :
    system.orientationPathVertex segments pair position ≠ .inr (.inr (.inr var)) := by
  unfold orientationPathVertex
  split_ifs <;> simp only [ne_eq, Sum.inr.injEq, Sum.inl_ne_inr, not_false_eq_true]

/-- The unused-variable indegree is the sum of its two exterior direction bits. -/
theorem orientationIndegree_unused
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (direction : system.OrientationEdge segments → Bool) (var : system.UnusedVariable) :
    orientationIndegree (system.orientationEndpoints segments) direction (.inr (.inr (.inr var))) =
      (direction (.inr (.inr (.inr (var, false))))).toNat +
        (direction (.inr (.inr (.inr (var, true))))).toNat := by
  let : DecidableEq (system.OrientationVertex segments) :=
    fun _ _ => Classical.propDecidable _
  have hpath (edge : (system.VariablePair × Fin segments) × Bool) :
      (if orientationDestination (system.orientationEndpoints segments) direction (.inl edge) =
        .inr (.inr (.inr var)) then (1 : ℕ) else 0) = 0 := by
    rcases edge with ⟨⟨pair, segment⟩, parallel⟩
    cases h : direction (.inl ((pair, segment), parallel)) <;>
      simp [orientationDestination, h, orientationEndpoints, orientationPathVertex_ne_unused]
  have hcycle (pair : system.VariablePair) :
      (if orientationDestination (system.orientationEndpoints segments) direction
          (.inr (.inl pair)) =
        .inr (.inr (.inr var)) then (1 : ℕ) else 0) = 0 := by
    cases h : direction (.inr (.inl pair)) <;>
      simp [orientationDestination, h, orientationEndpoints]
  have hoccurrence (edge : Fin occurrenceCount × Bool) :
      (if orientationDestination (system.orientationEndpoints segments) direction
        (.inr (.inr (.inl edge))) = .inr (.inr (.inr var)) then (1 : ℕ) else 0) = 0 := by
    rcases edge with ⟨occurrence, side⟩
    cases h : direction (.inr (.inr (.inl (occurrence, side)))) <;>
      simp [orientationDestination, h, orientationEndpoints]
  have hunused (other : system.UnusedVariable) (side : Bool) :
      (if orientationDestination (system.orientationEndpoints segments) direction
        (.inr (.inr (.inr (other, side)))) = .inr (.inr (.inr var)) then (1 : ℕ) else 0) =
      if other = var then (direction (.inr (.inr (.inr (other, side))))).toNat else 0 := by
    cases h : direction (.inr (.inr (.inr (other, side)))) <;>
      simp [orientationDestination, h, orientationEndpoints]
  unfold orientationIndegree
  simp only [Fintype.sum_sum_type, hpath, hcycle, hoccurrence, Finset.sum_const_zero, Nat.zero_add]
  rw [Fintype.sum_prod_type]
  simp only [hunused, Fintype.sum_bool, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  omega

end Permanents.ClauseSystem
