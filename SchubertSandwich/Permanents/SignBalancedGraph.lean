import SchubertSandwich.Permanents.OrientationDegrees

/-! # A disjoint edge with one permitted orientation -/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

variable {L R E : Type*} {δ : ℕ}

/-- Combining separate left and right endpoint maps puts the vertices in their two parts. -/
def bipartiteEndpoints (left : E → L) (right : E → R) (edge : E) : (L ⊕ R) × (L ⊕ R) :=
  (.inl (left edge), .inr (right edge))

/-- Add disjoint edges, each with one fresh vertex on either side. -/
def signBalancedEndpoints (left : E → L) (right : E → R) (edge : E ⊕ Fin δ) :
    ((L ⊕ Fin δ) ⊕ (R ⊕ Fin δ)) × ((L ⊕ Fin δ) ⊕ (R ⊕ Fin δ)) :=
  bipartiteEndpoints (Sum.map left id) (Sum.map right id) edge

/-- Each fresh left vertex has target one and each fresh right vertex has target zero. -/
def signBalancedTarget (left : L → ℕ) (right : R → ℕ) :
    (L ⊕ Fin δ) ⊕ (R ⊕ Fin δ) → ℕ :=
  Sum.elim (Sum.elim left (fun _ => 1)) (Sum.elim right (fun _ => 0))

/-- The old vertices embed into their respective parts. -/
def signBalancedOldVertex : L ⊕ R → (L ⊕ Fin δ) ⊕ (R ⊕ Fin δ) :=
  Sum.map Sum.inl Sum.inl

variable [Fintype E]

/-- The added edges contribute no indegree to an old vertex. -/
theorem signBalancedIndegree_old (left : E → L) (right : E → R)
    (direction : E ⊕ Fin δ → Bool) (vertex : L ⊕ R) :
    orientationIndegree (signBalancedEndpoints left right) direction
      (signBalancedOldVertex (δ := δ) vertex) =
      orientationIndegree (bipartiteEndpoints left right) (direction ∘ Sum.inl) vertex := by
  unfold orientationIndegree
  rw [Fintype.sum_sum_type]
  have hz (index : Fin δ) :
      (if orientationDestination (signBalancedEndpoints left right) direction (.inr index) =
        signBalancedOldVertex vertex then 1 else 0 : ℕ) = 0 := by
    cases vertex <;> cases h : direction (.inr index) <;>
      simp [orientationDestination, signBalancedEndpoints, bipartiteEndpoints,
        signBalancedOldVertex, h]
  simp only [hz, Finset.sum_const_zero, Nat.add_zero]
  apply Finset.sum_congr rfl
  intro edge _
  cases vertex <;> cases h : direction (.inl edge) <;>
    simp [orientationDestination, signBalancedEndpoints, bipartiteEndpoints,
      signBalancedOldVertex, h]

/-- A fresh left vertex receives only its own edge, when that edge points left. -/
theorem signBalancedIndegree_left (left : E → L) (right : E → R)
    (direction : E ⊕ Fin δ → Bool) (index : Fin δ) :
    orientationIndegree (signBalancedEndpoints left right) direction (.inl (.inr index)) =
      if direction (.inr index) then 0 else 1 := by
  unfold orientationIndegree
  rw [Fintype.sum_sum_type]
  have hz (edge : E) :
      (if orientationDestination (signBalancedEndpoints left right) direction (.inl edge) =
        .inl (.inr index) then 1 else 0 : ℕ) = 0 := by
    cases h : direction (.inl edge) <;>
      simp [orientationDestination, signBalancedEndpoints, bipartiteEndpoints, h]
  simp only [hz, Finset.sum_const_zero, Nat.zero_add]
  rw [Finset.sum_eq_single index]
  · cases h : direction (.inr index) <;>
      simp [orientationDestination, signBalancedEndpoints, bipartiteEndpoints, h]
  · intro other _ hne
    cases h : direction (.inr other) <;>
      simp [orientationDestination, signBalancedEndpoints, bipartiteEndpoints, h, hne]
  · simp

/-- A fresh right vertex receives only its own edge, when that edge points right. -/
theorem signBalancedIndegree_right (left : E → L) (right : E → R)
    (direction : E ⊕ Fin δ → Bool) (index : Fin δ) :
    orientationIndegree (signBalancedEndpoints left right) direction (.inr (.inr index)) =
      if direction (.inr index) then 1 else 0 := by
  unfold orientationIndegree
  rw [Fintype.sum_sum_type]
  have hz (edge : E) :
      (if orientationDestination (signBalancedEndpoints left right) direction (.inl edge) =
        .inr (.inr index) then 1 else 0 : ℕ) = 0 := by
    cases h : direction (.inl edge) <;>
      simp [orientationDestination, signBalancedEndpoints, bipartiteEndpoints, h]
  simp only [hz, Finset.sum_const_zero, Nat.zero_add]
  rw [Finset.sum_eq_single index]
  · cases h : direction (.inr index) <;>
      simp [orientationDestination, signBalancedEndpoints, bipartiteEndpoints, h]
  · intro other _ hne
    cases h : direction (.inr other) <;>
      simp [orientationDestination, signBalancedEndpoints, bipartiteEndpoints, h, hne]
  · simp

/-- The target conditions force each added edge to point to its left endpoint. -/
def signBalancedOrientationEquiv (left : E → L) (right : E → R)
    (bLeft : L → ℕ) (bRight : R → ℕ) :
    TargetOrientation (bipartiteEndpoints left right) (Sum.elim bLeft bRight) ≃
      TargetOrientation (signBalancedEndpoints (δ := δ) left right)
        (signBalancedTarget bLeft bRight) where
  toFun old := ⟨Sum.elim old.val (fun _ => false), fun vertex => by
    rcases vertex with (v | i) | (v | i)
    · exact (signBalancedIndegree_old left right _ (.inl v)).trans (old.property (.inl v))
    · rw [signBalancedIndegree_left]
      rfl
    · exact (signBalancedIndegree_old left right _ (.inr v)).trans (old.property (.inr v))
    · rw [signBalancedIndegree_right]
      rfl⟩
  invFun new := ⟨new.val ∘ Sum.inl, fun vertex =>
    (signBalancedIndegree_old left right new.val vertex).symm.trans <| by
      cases vertex <;> exact new.property (signBalancedOldVertex _)⟩
  left_inv _ := rfl
  right_inv new := by
    apply Subtype.ext
    funext edge
    rcases edge with e | i
    · rfl
    · have hi := new.property (.inl (.inr i))
      rw [signBalancedIndegree_left] at hi
      change (if new.val (.inr i) then 0 else 1) = 1 at hi
      change false = new.val (.inr i)
      cases h : new.val (.inr i) <;> simp_all

/-- Adding any number of disjoint forced edges leaves the orientation count unchanged. -/
theorem signBalancedOrientation_count (left : E → L) (right : E → R)
    (bLeft : L → ℕ) (bRight : R → ℕ) :
    orientationCount (signBalancedEndpoints (δ := δ) left right) (signBalancedTarget bLeft bRight) =
      orientationCount (bipartiteEndpoints left right) (Sum.elim bLeft bRight) :=
  (Nat.card_congr (signBalancedOrientationEquiv left right bLeft bRight)).symm

end Permanents
