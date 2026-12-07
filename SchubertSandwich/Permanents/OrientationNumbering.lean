import SchubertSandwich.Permanents.OrientationDegrees

/-! # Transporting orientations along vertex and edge numberings -/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

variable {V W E D : Type*}

/-- Rename both endpoints and the edge label by their given bijections. -/
def numberedEndpoints (vertices : V ≃ W) (edges : E ≃ D) (endpoints : E → V × V)
    (edge : D) : W × W :=
  let ends := endpoints (edges.symm edge)
  (vertices ends.1, vertices ends.2)

/-- At the number of an old edge, both endpoint numbers recover its original endpoints. -/
@[simp] theorem numberedEndpoints_at (vertices : V ≃ W) (edges : E ≃ D)
    (endpoints : E → V × V) (edge : E) :
    numberedEndpoints vertices edges endpoints (edges edge) =
      (vertices (endpoints edge).1, vertices (endpoints edge).2) := by
  simp only [numberedEndpoints, Equiv.symm_apply_apply]

variable [Fintype E] [Fintype D] [DecidableEq V] [DecidableEq W]

/-- Numbering edge labels and vertices preserves the indegree at every named vertex. -/
theorem orientationIndegree_numbering (vertices : V ≃ W) (edges : E ≃ D)
    (endpoints : E → V × V) (direction : D → Bool) (vertex : V) :
    orientationIndegree (numberedEndpoints vertices edges endpoints) direction (vertices vertex) =
      orientationIndegree endpoints (direction ∘ edges) vertex := by
  unfold orientationIndegree
  calc
    _ = ∑ edge : E, if orientationDestination (numberedEndpoints vertices edges endpoints)
        direction (edges edge) = vertices vertex then 1 else 0 :=
      (Equiv.sum_comp edges fun edge : D =>
        if orientationDestination (numberedEndpoints vertices edges endpoints) direction edge =
          vertices vertex then (1 : ℕ) else 0).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro edge _
      simp only [orientationDestination, Function.comp_apply, numberedEndpoints_at]
      by_cases h : direction (edges edge) = true <;> simp [h]

/-- The direction pulled back along the numbering gives a bijection on target orientations. -/
def orientationNumberingEquiv (vertices : V ≃ W) (edges : E ≃ D)
    (endpoints : E → V × V) (target : V → ℕ) :
    TargetOrientation (numberedEndpoints vertices edges endpoints) (target ∘ vertices.symm) ≃
      TargetOrientation endpoints target where
  toFun direction := ⟨direction.val ∘ edges, fun v => by
    rw [← orientationIndegree_numbering vertices edges]
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using direction.property (vertices v)⟩
  invFun direction := ⟨direction.val ∘ edges.symm, fun w => by
    have h := orientationIndegree_numbering vertices edges endpoints
      (direction.val ∘ edges.symm) (vertices.symm w)
    have hdir : (direction.val ∘ edges.symm) ∘ edges = direction.val := by
      funext edge
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [hdir, Equiv.apply_symm_apply] at h
    exact h.trans (direction.property (vertices.symm w))⟩
  left_inv direction := by
    apply Subtype.ext
    funext edge
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  right_inv direction := by
    apply Subtype.ext
    funext edge
    simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- The orientation count is unchanged by either numbering. -/
theorem orientationCount_numbering (vertices : V ≃ W) (edges : E ≃ D)
    (endpoints : E → V × V) (target : V → ℕ) :
    orientationCount (numberedEndpoints vertices edges endpoints) (target ∘ vertices.symm) =
      orientationCount endpoints target :=
  Nat.card_congr (orientationNumberingEquiv vertices edges endpoints target)

/-- The incidence degree is unchanged by either numbering. -/
theorem orientationDegree_numbering (vertices : V ≃ W) (edges : E ≃ D)
    (endpoints : E → V × V) (v : V) :
    orientationDegree (numberedEndpoints vertices edges endpoints) (vertices v) =
      orientationDegree endpoints v := by
  rw [orientationDegree_eq_indegrees, orientationDegree_eq_indegrees,
    orientationIndegree_numbering, orientationIndegree_numbering]
  rfl

omit [DecidableEq V] [DecidableEq W] in
/-- The sum of the targets is unchanged by numbering the vertices. -/
theorem orientationTargetSum_numbering [Fintype V] [Fintype W]
    (vertices : V ≃ W) (target : V → ℕ) :
    (∑ v : W, (target ∘ vertices.symm) v) = ∑ v : V, target v :=
  Equiv.sum_comp vertices.symm target

end Permanents
