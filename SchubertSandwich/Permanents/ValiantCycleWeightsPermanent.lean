import SchubertSandwich.Permanents.ValiantCycleWeights

/-! # The variable-consistency and clause-satisfaction permanents

The two full cycle choices of a variable are the two Boolean assignments. A clause
has one loop cover and one signed successor cover; a selected true literal deletes
the latter. Dummy vertices preserve these formulas for unused variables and empty clauses.
-/

noncomputable section

namespace Permanents

open Finset
open scoped Classical

private theorem rotation_cycleOn (count : ℕ) :
    (finRotate (count + 1)).IsCycleOn Set.univ := by
  cases count with
  | zero =>
    change (finRotate 1).IsCycleOn (Set.univ : Set (Fin 1))
    exact Equiv.Perm.isCycleOn_of_subsingleton _ _
  | succ count =>
    have hmove (i : Fin (count + 2)) : finRotate (count + 2) i ≠ i := by
      apply Equiv.Perm.mem_support.mp
      rw [support_finRotate]
      exact mem_univ _
    have hset : {i : Fin (count + 2) | finRotate (count + 2) i ≠ i} = Set.univ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hmove i
    have hc := (isCycle_finRotate (n := count)).isCycleOn
    simpa only [hset] using hc

private theorem prod_indicator {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    (∏ i, if p i then (1 : ℤ) else 0) = if ∀ i, p i then 1 else 0 := by
  by_cases h : ∀ i, p i
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

private theorem forall_rank_iff {M N : ℕ} (label : Fin M → Fin N) (v : Fin N)
    (p : Fin M → Prop) :
    (∀ rank : Fin (fibreCount label v), p ((fibreRankEquiv label v).symm rank).val) ↔
      ∀ j, label j = v → p j := by
  constructor
  · intro h j hj
    simpa only [Equiv.symm_apply_apply] using h (fibreRankEquiv label v ⟨j, hj⟩)
  · intro h rank
    exact h _ ((fibreRankEquiv label v).symm rank).property

namespace ClauseSystem

variable {V C M : ℕ}

/-- The variable permanent counts the Boolean values consistent with its selected occurrences. -/
theorem variableSelectedMatrix_permanent (system : ClauseSystem V C M)
    (choice : Fin M → Fin 2) (v : Fin V) :
    Matrix.permanent (system.variableSelectedMatrix choice v) = system.variableFactor choice v := by
  have hc := loopCycleMatrix_permanent (finRotate (fibreCount system.var v + 1))
    (rotation_cycleOn _) (system.variableSelectedLoopWeight choice v)
    (system.variableSelectedCycleWeight choice v)
  change Matrix.permanent (loopCycleMatrix _ _ _) = _
  rw [hc]
  simp only [variableSelectedLoopWeight, variableSelectedCycleWeight, Fin.prod_univ_succ,
    Fin.cases_zero, Fin.cases_succ, one_mul]
  rw [prod_indicator (fun rank : Fin (fibreCount system.var v) =>
    choice ((fibreRankEquiv system.var v).symm rank).val =
      truthPort (system.sign ((fibreRankEquiv system.var v).symm rank).val) false),
    prod_indicator (fun rank : Fin (fibreCount system.var v) =>
      choice ((fibreRankEquiv system.var v).symm rank).val =
        truthPort (system.sign ((fibreRankEquiv system.var v).symm rank).val) true)]
  simp only [forall_rank_iff system.var v
    (fun j => choice j = truthPort (system.sign j) false),
    forall_rank_iff system.var v (fun j => choice j = truthPort (system.sign j) true)]
  rw [variableFactor, Fintype.sum_bool]
  exact add_comm _ _

/-- A clause component has permanent one precisely when a selected occurrence makes it true. -/
theorem clauseSelectedMatrix_permanent (system : ClauseSystem V C M)
    (choice : Fin M → Fin 2) (c : Fin C) :
    Matrix.permanent (system.clauseSelectedMatrix choice c) = system.clauseFactor choice c := by
  have hc := loopCycleMatrix_permanent (finRotate (fibreCount system.clause c + 1))
    (rotation_cycleOn _) (fun _ => (1 : ℤ)) (system.clauseSelectedCycleWeight choice c)
  change Matrix.permanent (loopCycleMatrix _ _ _) = _
  rw [hc]
  simp only [prod_const_one, clauseSelectedCycleWeight, Fin.prod_univ_succ,
    Fin.cases_zero, Fin.cases_succ]
  by_cases hs : ∃ j, system.clause j = c ∧ choice j = 1
  · obtain ⟨j, hjc, hj⟩ := hs
    have hp : (∏ rank : Fin (fibreCount system.clause c),
        if choice ((fibreRankEquiv system.clause c).symm rank).val = 1 then (0 : ℤ)
        else 1) = 0 := by
      apply prod_eq_zero (mem_univ (fibreRankEquiv system.clause c ⟨j, hjc⟩))
      simp only [Equiv.symm_apply_apply, hj, ite_true]
    rw [hp]
    have hs' : ∃ occurrence, system.clause occurrence = c ∧ choice occurrence = 1 := ⟨j, hjc, hj⟩
    simp only [mul_zero, add_zero, clauseFactor, ite_eq_left hs']
  · have hnot (rank : Fin (fibreCount system.clause c)) :
        choice ((fibreRankEquiv system.clause c).symm rank).val ≠ 1 := by
      intro h
      exact hs ⟨_, ((fibreRankEquiv system.clause c).symm rank).property, h⟩
    have hp : (∏ rank : Fin (fibreCount system.clause c),
        if choice ((fibreRankEquiv system.clause c).symm rank).val = 1 then (0 : ℤ)
        else 1) = 1 := by
      apply prod_eq_one
      intro rank _
      exact ite_eq_right (hnot rank)
    rw [hp]
    simp [clauseFactor, hs]

end ClauseSystem

end Permanents
