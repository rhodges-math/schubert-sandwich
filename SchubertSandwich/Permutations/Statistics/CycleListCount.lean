import SchubertSandwich.Permutations.Statistics.TranspositionCyclesPaths
import Mathlib.GroupTheory.Perm.List

/-! # Counting cycles of a duplicate-free cycle list

Inserting a new head into a duplicate-free cycle joins its formerly fixed
point to the cycle of the remaining list. The cycle count therefore drops
by one for each element after the head, including the singleton case.
-/

namespace SchubertIntersections

open Equiv Equiv.Perm

/-- Reversing the order of two permutation factors preserves their number of cycle classes. -/
theorem permutationCycleCount_mul_comm {α : Type*} (f g : Perm α) :
    permutationCycleCount (f * g) = permutationCycleCount (g * f) := by
  have h := permutationCycleCount_conj (f * g) g
  simpa only [mul_assoc, mul_inv_cancel, mul_one] using h.symm

/-- A duplicate-free cycle list merges one cycle for every element after its head. -/
theorem cycleCount_formPerm_add {α : Type*} [Finite α] [DecidableEq α]
    (head : α) (tail : List α) (hnodup : (head :: tail).Nodup) :
    permutationCycleCount (head :: tail).formPerm + tail.length = Nat.card α := by
  induction tail generalizing head with
  | nil => simp only [List.formPerm_singleton, permutationCycleCount_one,
      List.length_nil, Nat.add_zero]
  | cons next tail ih =>
      have hnot : head ∉ next :: tail := hnodup.notMem
      have hfixed : (next :: tail).formPerm head = head := List.formPerm_apply_of_notMem hnot
      have hseparate : ¬SameCycle (next :: tail).formPerm head next := by
        intro hsame
        have heq := hsame.eq_of_left hfixed
        exact hnot (by simp only [List.mem_cons, heq, true_or])
      have hjoin := cycleCount_swap_join (next :: tail).formPerm head next hseparate
      have htail := ih next hnodup.of_cons
      rw [List.formPerm_cons_cons, permutationCycleCount_mul_comm]
      simp only [List.length_cons]
      omega

/-- A finite duplicate-free cycle list has the ambient size minus its tail length many cycles. -/
theorem cycleCount_formPerm {n : ℕ} (head : Fin n) (tail : List (Fin n))
    (hnodup : (head :: tail).Nodup) :
    permutationCycleCount (head :: tail).formPerm = n - tail.length := by
  have h := cycleCount_formPerm_add head tail hnodup
  rw [Nat.card_fin] at h
  omega

end SchubertIntersections
