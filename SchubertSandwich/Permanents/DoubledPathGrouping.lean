import SchubertSandwich.Permanents.DoubledOrientationCounts

/-! # Grouping orientations by the common count on each doubled path

A direction with constant forward count along each path consists of that count, one independent
labelled pair per segment, and its exterior directions. The grouping retains all edge labels.
-/

noncomputable section

namespace Permanents

open scoped Classical

variable {P O : Type*}

/-- The labelled edges of doubled paths together with all exterior edges. -/
abbrev DoubledEdges (P O : Type*) (segments : ℕ) := ((P × Fin segments) × Bool) ⊕ O

/-- Each path has the same forward count on all its segments. -/
def UniformPathCounts {segments : ℕ} (direction : DoubledEdges P O segments → Bool) : Prop :=
  ∀ pair i j, forwardCount (parallelDirections direction (pair, i)) =
    forwardCount (parallelDirections direction (pair, j))

/-- Path counts, their independent labelled segment choices, and all exterior directions. -/
abbrev DoubledPathData (P O : Type*) (segments : ℕ) :=
  Σ counts : P → Fin 3,
    (∀ pair, DoubledPathPattern segments (counts pair).val) × (O → Bool)

private theorem forwardCount_lt_three (pair : Bool × Bool) : forwardCount pair < 3 := by
  rcases pair with ⟨a, b⟩
  cases a <;> cases b <;> decide

/-- Expand the grouped choices into directions on the original labelled edges. -/
def doubledPathDataDirections {segments : ℕ} (data : DoubledPathData P O segments) :
    DoubledEdges P O segments → Bool
  | .inl ((pair, segment), parallel) =>
      if parallel then (data.2.1 pair segment).val.2 else (data.2.1 pair segment).val.1
  | .inr edge => data.2.2 edge

private theorem dataDirections_pair {segments : ℕ} (data : DoubledPathData P O segments)
    (pair : P) (segment : Fin segments) :
    parallelDirections (doubledPathDataDirections data) (pair, segment) =
      (data.2.1 pair segment).val := rfl

/-- Expanded data satisfy the common-count equations on every path. -/
theorem doubledPathDataDirections_uniform {segments : ℕ} (data : DoubledPathData P O segments) :
    UniformPathCounts (doubledPathDataDirections data) := by
  intro pair i j
  rw [dataDirections_pair, dataDirections_pair,
    (data.2.1 pair i).property, (data.2.1 pair j).property]

private def groupPathDirections (segments : ℕ) (hsegments : 0 < segments)
    (direction : {d : DoubledEdges P O segments → Bool // UniformPathCounts d}) :
    DoubledPathData P O segments :=
  ⟨fun pair => ⟨forwardCount (parallelDirections direction.val (pair, ⟨0, hsegments⟩)),
      forwardCount_lt_three _⟩,
    (fun pair segment => ⟨parallelDirections direction.val (pair, segment),
      direction.property pair segment ⟨0, hsegments⟩⟩), fun edge => direction.val (.inr edge)⟩

private theorem expand_group (segments : ℕ) (hsegments : 0 < segments)
    (direction : {d : DoubledEdges P O segments → Bool // UniformPathCounts d}) :
    doubledPathDataDirections (groupPathDirections segments hsegments direction) =
      direction.val := by
  funext edge
  rcases edge with ⟨⟨pair, segment⟩, parallel⟩ | edge
  · cases parallel <;> rfl
  · rfl

private theorem dataDirections_injective (segments : ℕ) (hsegments : 0 < segments) :
    Function.Injective (doubledPathDataDirections (P := P) (O := O) (segments := segments)) := by
  rintro ⟨leftCounts, leftPatterns, leftOutside⟩ ⟨rightCounts, rightPatterns, rightOutside⟩ h
  have hcounts : leftCounts = rightCounts := by
    funext pair
    apply Fin.ext
    have hp := congrArg (fun direction => forwardCount
      (parallelDirections direction (pair, ⟨0, hsegments⟩))) h
    simpa only [dataDirections_pair, (leftPatterns pair ⟨0, hsegments⟩).property,
      (rightPatterns pair ⟨0, hsegments⟩).property] using hp
  cases hcounts
  congr 1
  apply Prod.ext
  · funext pair segment
    apply Subtype.ext
    apply Prod.ext
    · exact congrFun h (.inl ((pair, segment), false))
    · exact congrFun h (.inl ((pair, segment), true))
  · funext edge
    exact congrFun h (.inr edge)

/-- Constant-count path orientations are exactly their grouped labelled choices. -/
def doubledPathGroupingEquiv (segments : ℕ) (hsegments : 0 < segments) :
    DoubledPathData P O segments ≃
      {direction : DoubledEdges P O segments → Bool // UniformPathCounts direction} :=
  Equiv.ofBijective
    (fun data => ⟨doubledPathDataDirections data, doubledPathDataDirections_uniform data⟩)
    ⟨fun _ _ h => dataDirections_injective segments hsegments (congrArg Subtype.val h), by
      intro direction
      exact ⟨groupPathDirections segments hsegments direction,
        Subtype.ext (expand_group segments hsegments direction)⟩⟩

end Permanents
