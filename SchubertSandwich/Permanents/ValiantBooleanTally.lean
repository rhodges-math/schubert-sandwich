import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import SchubertSandwich.Permanents.ValiantClauseSystem

/-! # Counting assignments from the variable and clause factors -/

noncomputable section

namespace Permanents.ClauseSystem

open Finset
open scoped Classical

variable {V C M : ℕ} (system : ClauseSystem V C M)

private theorem prod_variableFactor (choice : Fin M → Fin 2) :
    (∏ v, system.variableFactor choice v) =
      ∑ assignment : Fin V → Bool, if choice = system.ports assignment then 1 else 0 := by
  unfold variableFactor
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  rw [Fintype.prod_ite_zero, Finset.prod_const_one]
  congr 1
  exact propext ⟨fun h => funext (fun k => h (system.var k) k rfl),
    fun h _ k hv => (congrFun h k).trans (by rw [ports, hv])⟩

private theorem prod_clauseFactor (assignment : Fin V → Bool) :
    (∏ c, system.clauseFactor (system.ports assignment) c) =
      if system.Satisfies assignment then 1 else 0 := by
  unfold clauseFactor
  rw [Fintype.prod_ite_zero, Finset.prod_const_one]
  simp only [ports, truthPort_eq_one, Satisfies]
  by_cases hc : system.Satisfies assignment
  · exact (ite_eq_left hc).trans (ite_eq_left hc).symm
  · exact (ite_eq_right hc).trans (ite_eq_right hc).symm

private theorem sum_compatible (assignment : Fin V → Bool) :
    (∑ choice : Fin M → Fin 2, (if choice = system.ports assignment then 1 else 0) *
      ∏ c, system.clauseFactor choice c) = if system.Satisfies assignment then 1 else 0 := by
  rw [Finset.sum_eq_single (system.ports assignment)]
  · rw [ite_eq_left rfl, one_mul, prod_clauseFactor]
  · intro choice _ hne
    rw [ite_eq_right hne, zero_mul]
  · simp

/-- Summing products of the variable and clause factors counts the satisfying assignments.
Every assignment determines exactly one port selection, including when some variables are unused. -/
theorem sum_variable_clause_factors :
    (∑ choice : Fin M → Fin 2,
      (∏ v, system.variableFactor choice v) * (∏ c, system.clauseFactor choice c)) =
      (system.count : ℤ) := by
  simp_rw [prod_variableFactor, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [sum_compatible]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [count, Fintype.card_subtype]

end Permanents.ClauseSystem
