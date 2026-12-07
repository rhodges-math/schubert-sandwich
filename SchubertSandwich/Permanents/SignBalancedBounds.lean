import SchubertSandwich.Permanents.SignBalancedGraph

/-! # Degree and target bounds after adding the forced edge -/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

variable {L R E : Type*} {δ : ℕ} [Fintype E]

/-- The old target values are preserved by the vertex embedding. -/
@[simp] theorem signBalancedTarget_old (bLeft : L → ℕ) (bRight : R → ℕ) (vertex : L ⊕ R) :
    signBalancedTarget bLeft bRight (signBalancedOldVertex (δ := δ) vertex) =
      Sum.elim bLeft bRight vertex := by
  cases vertex <;> rfl

/-- Adding disjoint edges preserves the incidence degree at every old vertex. -/
theorem signBalancedDegree_old (left : E → L) (right : E → R) (vertex : L ⊕ R) :
    orientationDegree (signBalancedEndpoints left right) (signBalancedOldVertex (δ := δ) vertex) =
      orientationDegree (bipartiteEndpoints left right) vertex := by
  rw [orientationDegree_eq_indegrees, orientationDegree_eq_indegrees,
    signBalancedIndegree_old, signBalancedIndegree_old]
  rfl

/-- Each fresh left vertex has a single incident edge. -/
@[simp] theorem signBalancedDegree_left (left : E → L) (right : E → R) (index : Fin δ) :
    orientationDegree (signBalancedEndpoints left right) (.inl (.inr index)) = 1 := by
  rw [orientationDegree_eq_indegrees, signBalancedIndegree_left, signBalancedIndegree_left]
  rfl

/-- Each fresh right vertex has a single incident edge. -/
@[simp] theorem signBalancedDegree_right (left : E → L) (right : E → R) (index : Fin δ) :
    orientationDegree (signBalancedEndpoints left right) (.inr (.inr index)) = 1 := by
  rw [orientationDegree_eq_indegrees, signBalancedIndegree_right, signBalancedIndegree_right]
  rfl

/-- The additions preserve the bounds on both targeted incoming and complementary outgoing edges. -/
theorem signBalancedBounds (left : E → L) (right : E → R) (bLeft : L → ℕ) (bRight : R → ℕ)
    (h : ∀ vertex,
      let b := Sum.elim bLeft bRight vertex
      let degree := orientationDegree (bipartiteEndpoints left right) vertex
      b ≤ 2 ∧ b ≤ degree ∧ degree - b ≤ 2)
    (vertex : (L ⊕ Fin δ) ⊕ (R ⊕ Fin δ)) :
    let b := signBalancedTarget bLeft bRight vertex
    let degree := orientationDegree (signBalancedEndpoints left right) vertex
    b ≤ 2 ∧ b ≤ degree ∧ degree - b ≤ 2 := by
  dsimp only
  have hold (v : L ⊕ R) :
      let old := signBalancedOldVertex (δ := δ) v
      let b := signBalancedTarget bLeft bRight old
      let d := orientationDegree (signBalancedEndpoints left right) old
      b ≤ 2 ∧ b ≤ d ∧ d - b ≤ 2 := by
    simpa only [signBalancedTarget_old, signBalancedDegree_old] using h v
  rcases vertex with (v | i) | (v | i)
  · exact hold (.inl v)
  · rw [signBalancedDegree_left]
    simp [signBalancedTarget]
  · exact hold (.inr v)
  · rw [signBalancedDegree_right]
    simp [signBalancedTarget]

variable [Fintype L] [Fintype R]

/-- Each added edge increases the sum of targets by one. -/
theorem signBalancedTarget_sum (bLeft : L → ℕ) (bRight : R → ℕ) :
    (∑ vertex : (L ⊕ Fin δ) ⊕ (R ⊕ Fin δ), signBalancedTarget bLeft bRight vertex) =
      (∑ vertex, bLeft vertex) + (∑ vertex, bRight vertex) + δ := by
  simp only [signBalancedTarget, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

end Permanents
