import SchubertSandwich.Permanents.DoubledTargetGrouping

/-! # Extreme orientations as a restriction of the labelled count groups

The count on the first segment reads back each group's common path count. Restricting the
grouping bijection to counts zero or two therefore gives exactly the extreme target directions.
-/

noncomputable section

namespace Permanents

open scoped Classical

variable {P O V : Type*} [Fintype P] [Fintype O] [DecidableEq V]

/-- The grouping bijection restricts to profiles and directions with no mixed path. -/
def extremeTargetGroupingEquiv (segments : ℕ) (hsegments : 0 < segments)
    (endpoints : DoubledEdges P O segments → V × V) (target : V → ℕ)
    (hparallel : ∀ pair segment,
      endpoints (.inl ((pair, segment), false)) = endpoints (.inl ((pair, segment), true)))
    (huniform : ∀ direction : TargetOrientation endpoints target, UniformPathCounts direction.val) :
    {data : DoubledPathData P O segments //
      DoubledProfileTarget segments endpoints target data.1 data.2.2 ∧
        ∀ pair, data.1 pair ≠ 1} ≃
      {direction : TargetOrientation endpoints target // ∀ pair,
        forwardCount (parallelDirections direction.val (pair, (⟨0, hsegments⟩ : Fin segments))) ≠ 1}
    where
  toFun data :=
    ⟨targetDoubledPathGroupingEquiv segments hsegments endpoints target hparallel huniform
      ⟨data.val, data.property.1⟩, by
      intro pair
      change forwardCount (data.val.2.1 pair ⟨0, hsegments⟩).val ≠ 1
      rw [(data.val.2.1 pair ⟨0, hsegments⟩).property]
      exact fun h => data.property.2 pair (Fin.ext h)⟩
  invFun direction := by
    let e := targetDoubledPathGroupingEquiv segments hsegments endpoints target hparallel huniform
    let data := e.symm direction.val
    have hread : doubledPathDataDirections data.val = direction.val.val :=
      congrArg Subtype.val (e.apply_symm_apply direction.val)
    refine ⟨data.val, data.property, fun pair => ?_⟩
    have h := direction.property pair
    rw [← hread] at h
    change forwardCount (data.val.2.1 pair ⟨0, hsegments⟩).val ≠ 1 at h
    rw [(data.val.2.1 pair ⟨0, hsegments⟩).property] at h
    exact fun heq => h (congrArg Fin.val heq)
  left_inv data := by
    apply Subtype.ext
    let e := targetDoubledPathGroupingEquiv segments hsegments endpoints target hparallel huniform
    change (e.symm (e ⟨data.val, data.property.1⟩)).val = data.val
    exact congrArg
      (fun d : {d : DoubledPathData P O segments //
        DoubledProfileTarget segments endpoints target d.1 d.2.2} => d.val)
      (e.symm_apply_apply ⟨data.val, data.property.1⟩)
  right_inv direction := by
    apply Subtype.ext
    let e := targetDoubledPathGroupingEquiv segments hsegments endpoints target hparallel huniform
    exact e.apply_symm_apply direction.val

/-- The original target count and its extreme-direction restriction have the same low bits. -/
theorem targetOrientation_extreme_modEq
    (segments : ℕ) (hsegments : 0 < segments)
    (endpoints : DoubledEdges P O segments → V × V) (target : V → ℕ)
    (hparallel : ∀ pair segment,
      endpoints (.inl ((pair, segment), false)) = endpoints (.inl ((pair, segment), true)))
    (huniform : ∀ direction : TargetOrientation endpoints target, UniformPathCounts direction.val) :
    Nat.ModEq (2 ^ segments) (Nat.card (TargetOrientation endpoints target))
      (Nat.card {direction : TargetOrientation endpoints target // ∀ pair,
        forwardCount (parallelDirections direction.val
          (pair, (⟨0, hsegments⟩ : Fin segments))) ≠ 1}) := by
  rw [← Nat.card_congr
    (extremeTargetGroupingEquiv segments hsegments endpoints target hparallel huniform)]
  exact card_targetOrientation_modEq_extreme segments hsegments endpoints target hparallel huniform

end Permanents
