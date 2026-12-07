import SchubertSandwich.Permanents.ExactlyOneOrientations

/-! # Addresses of the doubled-path vertices

An endpoint or internal path vertex records its variable pair and path level. These addresses
distinguish the ends of every doubled segment and show that the labelled multigraph has no loops.
-/

namespace Permanents.ClauseSystem

variable {variableCount clauseCount occurrenceCount : ℕ}

/-- Read a path level from its paired endpoint or internal vertex. -/
def orientationPathAddress (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (segments : ℕ) : system.OrientationVertex segments →
      Option (system.VariablePair × Fin (segments + 1))
  | .inl _ => none
  | .inr (.inl (pair, side)) => some (pair, if side then Fin.last segments else 0)
  | .inr (.inr (.inl (pair, level))) =>
      some (pair, ⟨level.val + 1, by have := level.isLt; omega⟩)
  | .inr (.inr (.inr _)) => none

/-- The address reader recovers the pair and level of every constructed path vertex. -/
theorem orientationPathAddress_vertex
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (pair : system.VariablePair) (level : Fin (segments + 1)) :
    system.orientationPathAddress segments (system.orientationPathVertex segments pair level) =
      some (pair, level) := by
  unfold orientationPathVertex
  split_ifs with hzero hlast
  · have heq : level = 0 := Fin.ext hzero
    subst level
    rfl
  · have heq : level = Fin.last segments := Fin.ext hlast
    subst level
    rfl
  · simp only [orientationPathAddress]
    congr 2
    apply Fin.ext
    change level.val - 1 + 1 = level.val
    omega

/-- Equal vertices on the labelled paths have the same pair and level. -/
theorem orientationPathVertex_eq_iff
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (left right : system.VariablePair) (i j : Fin (segments + 1)) :
    system.orientationPathVertex segments left i = system.orientationPathVertex segments right j ↔
      left = right ∧ i = j := by
  constructor
  · intro h
    have haddress := congrArg (system.orientationPathAddress segments) h
    rw [orientationPathAddress_vertex, orientationPathAddress_vertex] at haddress
    exact Prod.mk.inj (Option.some.inj haddress)
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Level zero is the A endpoint of the variable pair. -/
theorem orientationPathVertex_zero
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (pair : system.VariablePair) :
    system.orientationPathVertex segments pair 0 = .inr (.inl (pair, false)) := rfl

/-- The last level of a nonempty path is its B endpoint. -/
theorem orientationPathVertex_last
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hsegments : 0 < segments) (pair : system.VariablePair) :
    system.orientationPathVertex segments pair (Fin.last segments) = .inr (.inl (pair, true)) := by
  simp only [orientationPathVertex, Fin.val_last, Nat.ne_of_gt hsegments, ↓reduceDIte]

/-- A vertex on a variable path is different from every constraint vertex. -/
theorem orientationPathVertex_ne_constraint
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (pair : system.VariablePair) (level : Fin (segments + 1))
    (constraint : Fin clauseCount × Bool) :
    system.orientationPathVertex segments pair level ≠ .inl constraint := by
  unfold orientationPathVertex
  split_ifs <;> exact Sum.inr_ne_inl

/-- Every labelled edge has two different endpoints before subdivision. -/
theorem orientationEndpoints_distinct
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (edge : system.OrientationEdge segments) :
    (system.orientationEndpoints segments edge).1 ≠
      (system.orientationEndpoints segments edge).2 := by
  rcases edge with ⟨⟨pair, segment⟩, parallel⟩ | (pair | (⟨occurrence, side⟩ | ⟨var, side⟩))
  all_goals dsimp only [orientationEndpoints]
  · intro h
    have hlevel := ((orientationPathVertex_eq_iff system segments _ _ _ _).mp h).2
    have hval := congrArg Fin.val hlevel
    change segment.val = segment.val + 1 at hval
    omega
  · intro h
    have hside := congrArg (fun p : system.VariablePair × Bool => p.2)
      (Sum.inl.inj (Sum.inr.inj h))
    exact Bool.false_ne_true hside
  · exact Sum.inr_ne_inl
  · intro h
    exact Sum.inl_ne_inr (Sum.inr.inj h)

end Permanents.ClauseSystem
