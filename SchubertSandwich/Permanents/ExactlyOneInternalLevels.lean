import SchubertSandwich.Permanents.ExactlyOnePathVertices
import SchubertSandwich.Permanents.OrientationHeads
import SchubertSandwich.Permanents.DoubledPathGrouping

/-! # Indegree equations at internal doubled-path levels

An internal vertex receives the forward edges of the preceding segment and the backward edges
of the following segment. Its target two equates the two forward counts.
-/

noncomputable section

namespace Permanents.ClauseSystem

open scoped Classical BigOperators

variable {variableCount clauseCount occurrenceCount : ℕ}

/-- Internal level j is the path position j+1. -/
theorem orientationPathVertex_internal
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (pair : system.VariablePair) (level : Fin (segments - 1)) :
    system.orientationPathVertex segments pair ⟨level.val + 1, by have := level.isLt; omega⟩ =
      .inr (.inr (.inl (pair, level))) := by
  have hzero : level.val + 1 ≠ 0 := by omega
  have hlast : level.val + 1 ≠ segments := by have := level.isLt; omega
  simp only [orientationPathVertex, hzero, hlast, ↓reduceDIte, Nat.add_sub_cancel]

/-- Equality with an internal path vertex fixes both the pair and the path level. -/
theorem orientationPathVertex_eq_internal_iff
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (other pair : system.VariablePair) (position : Fin (segments + 1))
    (level : Fin (segments - 1)) :
    system.orientationPathVertex segments other position = .inr (.inr (.inl (pair, level))) ↔
      other = pair ∧ position.val = level.val + 1 := by
  rw [← orientationPathVertex_internal system segments pair level,
    orientationPathVertex_eq_iff]
  simp only [Fin.ext_iff]

/-- An internal vertex receives contributions only from its two adjacent labelled segments. -/
theorem orientationIndegree_internal
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (direction : system.OrientationEdge segments → Bool) (pair : system.VariablePair)
    (level : Fin (segments - 1)) :
    orientationIndegree (system.orientationEndpoints segments) direction
        (.inr (.inr (.inl (pair, level)))) =
      (direction (.inl ((pair, ⟨level.val, by have := level.isLt; omega⟩), false))).toNat +
      (direction (.inl ((pair, ⟨level.val, by have := level.isLt; omega⟩), true))).toNat +
      (!(direction (.inl ((pair, ⟨level.val + 1, by have := level.isLt; omega⟩), false)))).toNat +
      (!(direction (.inl ((pair, ⟨level.val + 1, by have := level.isLt; omega⟩),
        true)))).toNat := by
  let : DecidableEq (system.OrientationVertex segments) :=
    fun _ _ => Classical.propDecidable _
  have hsource (other : system.VariablePair) (segment : Fin segments) :
      system.orientationPathVertex segments other ⟨segment.val, by omega⟩ =
        .inr (.inr (.inl (pair, level))) ↔
      other = pair ∧ segment = (⟨level.val + 1, by have := level.isLt; omega⟩ : Fin segments) := by
    rw [orientationPathVertex_eq_internal_iff]
    simp only [Fin.ext_iff]
  have htarget (other : system.VariablePair) (segment : Fin segments) :
      system.orientationPathVertex segments other ⟨segment.val + 1, by omega⟩ =
        .inr (.inr (.inl (pair, level))) ↔
      other = pair ∧ segment = (⟨level.val, by have := level.isLt; omega⟩ : Fin segments) := by
    rw [orientationPathVertex_eq_internal_iff]
    simp only [Fin.ext_iff, Nat.add_right_cancel_iff]
  rw [orientationIndegree_eq_end_sums]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, orientationEndpoints,
    hsource, htarget, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, ite_false,
    Finset.sum_const_zero, Nat.add_zero]
  simp only [ite_and, Finset.sum_ite_irrel, Fintype.sum_bool, Finset.sum_add_distrib,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  omega

/-- Every target orientation has constant forward count along each nonempty doubled path. -/
theorem ExactOrientation.uniformPathCounts
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hsegments : 0 < segments) (direction : system.ExactOrientation segments) :
    UniformPathCounts direction.val := by
  let count : system.VariablePair → Fin segments → ℕ := fun pair segment =>
    forwardCount (direction.val (.inl ((pair, segment), false)),
      direction.val (.inl ((pair, segment), true)))
  have hadjacent (pair : system.VariablePair) (level : Fin (segments - 1)) :
      count pair (level.castLE (Nat.sub_le segments 1)) =
        count pair (Fin.cast (Nat.sub_add_cancel hsegments) level.succ) := by
    have htarget := direction.property (.inr (.inr (.inl (pair, level))))
    rw [orientationIndegree_internal] at htarget
    exact (doubledPath_internal_iff _ _).mp htarget
  intro pair i j
  have hconstant : ∀ k (hk : k < segments),
      count pair ⟨k, hk⟩ = count pair ⟨0, hsegments⟩ := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
        intro hk
        have hlevel : k < segments - 1 := by omega
        exact (hadjacent pair ⟨k, hlevel⟩).symm.trans (ih (by omega))
  exact (hconstant i.val i.isLt).trans (hconstant j.val j.isLt).symm

end Permanents.ClauseSystem
