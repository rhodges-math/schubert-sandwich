import SchubertSandwich.Permanents.DoubledPathRepresentatives
import SchubertSandwich.Permanents.DoubledPathGroupingCount

/-! # Counting target orientations by doubled-path profiles

The target equations can be checked on one representative of each common-count group.
Grouping retains exactly the labelled segment multiplicity, so mixed groups vanish in low bits.
-/

noncomputable section

namespace Permanents

open scoped Classical

variable {P O V : Type*} [Fintype P] [Fintype O] [DecidableEq V]

/-- The fixed representative of a path-count profile has the specified target indegrees. -/
def DoubledProfileTarget (segments : ℕ) (endpoints : DoubledEdges P O segments → V × V)
    (target : V → ℕ) (counts : P → Fin 3) (outside : O → Bool) : Prop :=
  ∀ vertex, orientationIndegree endpoints
    (doubledPathRepresentative segments counts outside) vertex = target vertex

/-- Grouping is a bijection between accepted profiles with labels and target orientations. -/
def targetDoubledPathGroupingEquiv (segments : ℕ) (hsegments : 0 < segments)
    (endpoints : DoubledEdges P O segments → V × V) (target : V → ℕ)
    (hparallel : ∀ pair segment,
      endpoints (.inl ((pair, segment), false)) = endpoints (.inl ((pair, segment), true)))
    (huniform : ∀ direction : TargetOrientation endpoints target, UniformPathCounts direction.val) :
    {data : DoubledPathData P O segments //
      DoubledProfileTarget segments endpoints target data.1 data.2.2} ≃
      TargetOrientation endpoints target where
  toFun data := ⟨doubledPathDataDirections data.val, fun vertex =>
    (doubledPathRepresentative_indegree segments endpoints hparallel data.val vertex).trans
      (data.property vertex)⟩
  invFun direction := by
    let grouped := (doubledPathGroupingEquiv segments hsegments).symm
      ⟨direction.val, huniform direction⟩
    have hread : doubledPathDataDirections grouped = direction.val :=
      congrArg Subtype.val ((doubledPathGroupingEquiv segments hsegments).apply_symm_apply
        ⟨direction.val, huniform direction⟩)
    refine ⟨grouped, fun vertex => ?_⟩
    exact (doubledPathRepresentative_indegree segments endpoints hparallel
      grouped vertex).symm.trans
      (by rw [hread]; exact direction.property vertex)
  left_inv data := by
    apply Subtype.ext
    exact (doubledPathGroupingEquiv segments hsegments).symm_apply_apply data.val
  right_inv direction := by
    apply Subtype.ext
    change doubledPathDataDirections ((doubledPathGroupingEquiv segments hsegments).symm
      ⟨direction.val, huniform direction⟩) = direction.val
    exact congrArg (fun d : {d : DoubledEdges P O segments → Bool // UniformPathCounts d} => d.val)
      ((doubledPathGroupingEquiv segments hsegments).apply_symm_apply
        ⟨direction.val, huniform direction⟩)

/-- Mixed doubled paths may be deleted from the target count modulo two to the path length. -/
theorem card_targetOrientation_modEq_extreme (segments : ℕ) (hsegments : 0 < segments)
    (endpoints : DoubledEdges P O segments → V × V) (target : V → ℕ)
    (hparallel : ∀ pair segment,
      endpoints (.inl ((pair, segment), false)) = endpoints (.inl ((pair, segment), true)))
    (huniform : ∀ direction : TargetOrientation endpoints target, UniformPathCounts direction.val) :
    Nat.ModEq (2 ^ segments) (Nat.card (TargetOrientation endpoints target))
      (Nat.card {data : DoubledPathData P O segments //
        DoubledProfileTarget segments endpoints target data.1 data.2.2 ∧
          ∀ pair, data.1 pair ≠ 1}) := by
  rw [← Nat.card_congr
    (targetDoubledPathGroupingEquiv segments hsegments endpoints target hparallel huniform)]
  exact card_doubledPathData_modEq_extreme segments
    (DoubledProfileTarget segments endpoints target)

end Permanents
