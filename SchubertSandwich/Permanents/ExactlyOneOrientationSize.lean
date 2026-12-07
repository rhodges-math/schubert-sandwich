import SchubertSandwich.Permanents.ExactlyOneOrientations

/-! # Size and target balance of the exactly-one orientation graph

Padding each empty occurrence fibre by one pair accounts precisely for unused variables.
The resulting vertex targets sum to the number of labelled edges before subdivision.
-/

noncomputable section

namespace Permanents.ClauseSystem

open scoped Classical BigOperators

variable {variableCount clauseCount occurrenceCount : ℕ}

/-- One pair per occurrence, together with one pair for every unused variable. -/
theorem card_variablePair (system : ClauseSystem variableCount clauseCount occurrenceCount) :
    Nat.card system.VariablePair = occurrenceCount + Nat.card system.UnusedVariable := by
  change Nat.card (Σ var : Fin variableCount, Fin (max (fibreCount system.var var) 1)) = _
  rw [Nat.card_sigma]
  simp only [Nat.card_fin]
  have hmax (var : Fin variableCount) : max (fibreCount system.var var) 1 =
      fibreCount system.var var + if fibreCount system.var var = 0 then 1 else 0 := by
    cases h : fibreCount system.var var with
    | zero => simp
    | succ count => simp
  simp_rw [hmax]
  rw [Finset.sum_add_distrib, sum_fibreCount]
  congr 1
  simp only [UnusedVariable, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.sum_boole, Nat.cast_id]

/-- The number of pre-subdivision vertices is linear in the path lengths and occurrence count. -/
theorem card_orientationVertex (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (segments : ℕ) : Nat.card (system.OrientationVertex segments) =
      2 * clauseCount + 2 * Nat.card system.VariablePair +
        Nat.card system.VariablePair * (segments - 1) + Nat.card system.UnusedVariable := by
  simp only [OrientationVertex, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- Every segment has two labelled edges, besides the cyclic and literal-incidence edges. -/
theorem card_orientationEdge (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (segments : ℕ) : Nat.card (system.OrientationEdge segments) =
      2 * segments * Nat.card system.VariablePair + Nat.card system.VariablePair +
        2 * occurrenceCount + 2 * Nat.card system.UnusedVariable := by
  simp only [OrientationEdge, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- Nonempty constraints have targets one and arity minus one, whose sum is their arity. -/
theorem orientationTargets_constraint_sum
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hnonempty : ∀ clause, 0 < fibreCount system.clause clause) :
    (∑ vertex : Fin clauseCount × Bool, system.orientationTargets segments (.inl vertex)) =
      occurrenceCount := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ clause, fibreCount system.clause clause := by
      apply Finset.sum_congr rfl
      intro clause _
      rw [Fintype.sum_bool]
      exact Nat.sub_add_cancel (hnonempty clause)
    _ = occurrenceCount := sum_fibreCount system.clause

/-- The total target indegree equals the number of labelled edges of the construction. -/
theorem orientationTargets_sum (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (segments : ℕ) (hsegments : 0 < segments)
    (hnonempty : ∀ clause, 0 < fibreCount system.clause clause) :
    (∑ vertex, system.orientationTargets segments vertex) =
      Nat.card (system.OrientationEdge segments) := by
  rw [Fintype.sum_sum_type]
  rw [orientationTargets_constraint_sum system segments hnonempty]
  simp only [Fintype.sum_sum_type, orientationTargets, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]
  rw [card_orientationEdge]
  have hpairs := card_variablePair system
  simp only [Nat.card_eq_fintype_card] at hpairs ⊢
  simp only [hpairs]
  cases segments with
  | zero => omega
  | succ segments => simp only [Nat.succ_sub_one]; ring

end Permanents.ClauseSystem
