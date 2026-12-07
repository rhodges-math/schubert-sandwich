import SchubertSandwich.Permanents.Orientations

/-! # Subdivision preserves target orientations

Each labelled edge gets its own new vertex of target indegree one. Its two incident directions
must be opposite in the old-to-new endpoint convention, so they recover one original direction.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Subdivide an edge into the incidences of its two old endpoints with its new vertex. -/
def subdivisionEndpoints (endpoints : E → V × V) (edge : E × Bool) : (V ⊕ E) × (V ⊕ E) :=
  (.inl (if edge.2 then (endpoints edge.1).2 else (endpoints edge.1).1), .inr edge.1)

/-- The new vertices each have target one, and old targets are unchanged. -/
def subdivisionTarget (target : V → ℕ) : V ⊕ E → ℕ := Sum.elim target (fun _ => 1)

/-- Direct both new edges along the original oriented edge. -/
def subdivisionDirection (direction : E → Bool) (edge : E × Bool) : Bool :=
  if edge.2 then !direction edge.1 else direction edge.1

/-- The indegree at a new vertex is the sum of its two incident direction bits. -/
theorem subdivisionIndegree_new (endpoints : E → V × V) (direction : E × Bool → Bool)
    (edge : E) :
    orientationIndegree (subdivisionEndpoints endpoints) direction (.inr edge) =
      (direction (edge, false)).toNat + (direction (edge, true)).toNat := by
  unfold orientationIndegree
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single edge]
  · rw [Fintype.sum_bool]
    cases hf : direction (edge, false) <;> cases ht : direction (edge, true) <;>
      simp [orientationDestination, subdivisionEndpoints, hf, ht]
  · intro other _ hother
    rw [Fintype.sum_bool]
    cases hf : direction (other, false) <;> cases ht : direction (other, true) <;>
      simp [orientationDestination, subdivisionEndpoints, hf, ht, hother]
  · simp

/-- Extending an orientation along subdivisions leaves each old indegree unchanged. -/
theorem subdivisionIndegree_old (endpoints : E → V × V) (direction : E → Bool)
    (vertex : V) :
    orientationIndegree (subdivisionEndpoints endpoints) (subdivisionDirection direction)
      (.inl vertex) = orientationIndegree endpoints direction vertex := by
  unfold orientationIndegree
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro edge _
  rw [Fintype.sum_bool]
  cases h : direction edge <;>
    simp [orientationDestination, subdivisionEndpoints, subdivisionDirection, h]

private theorem opposite_bits (a b : Bool) : a.toNat + b.toNat = 1 ↔ b = !a := by
  cases a <;> cases b <;> decide

private theorem subdivisionDirection_decode (endpoints : E → V × V)
    (direction : E × Bool → Bool)
    (hnew : ∀ edge,
      orientationIndegree (subdivisionEndpoints endpoints) direction (.inr edge) = 1) :
    subdivisionDirection (fun edge => direction (edge, false)) = direction := by
  funext ⟨edge, side⟩
  have h := (opposite_bits _ _).mp
    ((subdivisionIndegree_new endpoints direction edge).symm.trans (hnew edge))
  cases side
  · rfl
  · exact h.symm

/-- Every target orientation extends uniquely through the distinct subdivision vertices. -/
def subdivisionOrientationEquiv (endpoints : E → V × V) (target : V → ℕ) :
    TargetOrientation endpoints target ≃
      TargetOrientation (subdivisionEndpoints endpoints) (subdivisionTarget target) where
  toFun direction := ⟨subdivisionDirection direction.val, by
    intro vertex
    cases vertex with
    | inl vertex =>
        exact (subdivisionIndegree_old endpoints direction.val vertex).trans
          (direction.property vertex)
    | inr edge =>
        rw [subdivisionIndegree_new]
        change (direction.val edge).toNat + (!direction.val edge).toNat = 1
        cases direction.val edge <;> rfl⟩
  invFun direction := ⟨fun edge => direction.val (edge, false), by
    intro vertex
    have hdecode := subdivisionDirection_decode endpoints direction.val
      (fun edge => direction.property (.inr edge))
    rw [← subdivisionIndegree_old endpoints, hdecode]
    exact direction.property (.inl vertex)⟩
  left_inv direction := by apply Subtype.ext; rfl
  right_inv direction := by
    apply Subtype.ext
    exact subdivisionDirection_decode endpoints direction.val
      (fun edge => direction.property (.inr edge))

/-- The subdivision does not change the number of target orientations. -/
theorem orientationCount_subdivision (endpoints : E → V × V) (target : V → ℕ) :
    orientationCount (subdivisionEndpoints endpoints) (subdivisionTarget target) =
      orientationCount endpoints target :=
  (Nat.card_congr (subdivisionOrientationEquiv endpoints target)).symm

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- Every subdivided edge runs between the old-vertex part and the new-vertex part. -/
theorem subdivisionEndpoints_bipartite (endpoints : E → V × V) (edge : E × Bool) :
    ∃ vertex, subdivisionEndpoints endpoints edge = (.inl vertex, .inr edge.1) :=
  ⟨_, rfl⟩

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- Distinct labelled half-edges have distinct ordered endpoint pairs, so subdivision is simple. -/
theorem subdivisionEndpoints_injective (endpoints : E → V × V)
    (hdistinct : ∀ edge, (endpoints edge).1 ≠ (endpoints edge).2) :
    Function.Injective (subdivisionEndpoints endpoints) := by
  rintro ⟨edge, side⟩ ⟨other, otherSide⟩ h
  have hedge : edge = other := Sum.inr.inj (congrArg Prod.snd h)
  subst other
  have hvertex := Sum.inl.inj (congrArg Prod.fst h)
  cases side <;> cases otherSide
  · rfl
  · exact False.elim (hdistinct edge hvertex)
  · exact False.elim (hdistinct edge hvertex.symm)
  · rfl

end Permanents
