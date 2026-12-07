import SchubertSandwich.Permutations.Statistics.TranspositionCyclesSplit
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-! # Splitting an explicitly ordered cycle at a fixed position

Right multiplication by the transposition interchanging the first position and an
interior position removes the initial segment ending at the latter position. The first
position remains in the cycle on the remaining suffix.
-/

namespace SchubertIntersections

open Equiv Equiv.Perm

private theorem appendCycle {α : Type*} [DecidableEq α] (xs : List α) (a b : α) :
    ((xs ++ [a]) ++ [b]).formPerm = (xs ++ [a]).formPerm * swap a b := by
  simpa only [List.append_assoc, List.singleton_append] using List.formPerm_append_pair xs a b

/-- The separated prefix and the cycle containing the fixed position are explicit lists. -/
theorem formPerm_mul_swap_star {α : Type*} [DecidableEq α]
    (h : α) (left : List α) (x : α) (right : List α)
    (hn : (h :: (left ++ x :: right)).Nodup) :
    (h :: (left ++ x :: right)).formPerm * swap h x =
      (left ++ [x]).formPerm * (h :: right).formPerm := by
  induction right using List.reverseRecOn with
  | nil =>
    have hrotate : (h :: (left ++ [x])).rotate 1 = left ++ [x, h] := by
      simp [List.rotate_cons_succ, List.append_assoc]
    rw [← List.formPerm_rotate_one _ hn, hrotate, List.formPerm_append_pair, swap_comm x h,
      mul_assoc, swap_mul_self, mul_one, List.formPerm_singleton, mul_one]
  | append_singleton right b ih =>
    let before := h :: (left ++ x :: right)
    have hs : (before ++ [b]).Nodup := by
      simpa only [before, List.cons_append, List.append_assoc] using hn
    have hbefore : before.Nodup := (List.nodup_append.mp hs).1
    have hb : b ∉ before := fun hb' => (List.nodup_append.mp hs).2.2 b hb' b (by simp) rfl
    have hbh : b ≠ h := fun e => hb (by simp [before, e])
    have hbx : b ≠ x := fun e => hb (by simp [before, e])
    rcases List.eq_nil_or_concat right with e | ⟨rest, a, e⟩
    · subst right
      have hc : swap x b * swap h x = swap h x * swap h b := by
        rw [swap_mul_eq_mul_swap, swap_inv, swap_apply_right,
          swap_apply_of_ne_of_ne hbh hbx]
      rw [show (h :: (left ++ x :: ([] ++ [b]))) = ((h :: left) ++ [x]) ++ [b] by
        simp only [List.nil_append, List.cons_append, List.append_assoc]]
      rw [appendCycle, mul_assoc, hc, ← mul_assoc]
      change ((h :: (left ++ [x])).formPerm * swap h x) * swap h b =
        (left ++ [x]).formPerm * [h, b].formPerm
      rw [ih hbefore, List.formPerm_singleton, mul_one, List.formPerm_pair]
    · rw [List.concat_eq_append] at e
      subst right
      have ha : a ∈ rest ++ [a] := List.mem_append_right _ (List.mem_singleton.mpr rfl)
      have hah : a ≠ h := fun e =>
        (List.nodup_cons.mp hbefore).1 (List.mem_append_right _ (List.mem_cons_of_mem _ (e ▸ ha)))
      have hax : a ≠ x := fun e =>
        (List.nodup_cons.mp ((List.nodup_append.mp (List.nodup_cons.mp hbefore).2).2.1)).1 (e ▸ ha)
      have hc : swap a b * swap h x = swap h x * swap a b := by
        rw [swap_mul_eq_mul_swap, swap_inv, swap_apply_of_ne_of_ne hah hax,
          swap_apply_of_ne_of_ne hbh hbx]
      rw [show (h :: (left ++ x :: ((rest ++ [a]) ++ [b]))) =
          (((h :: left) ++ x :: rest) ++ [a]) ++ [b] by
        simp only [List.cons_append, List.append_assoc]]
      rw [appendCycle, mul_assoc, hc, ← mul_assoc]
      rw [show (((h :: left) ++ (x :: rest)) ++ [a]) = h :: (left ++ x :: (rest ++ [a])) by
        simp only [List.cons_append, List.append_assoc]]
      rw [ih hbefore, mul_assoc,
        show (h :: ((rest ++ [a]) ++ [b])) = ((h :: rest) ++ [a]) ++ [b] by
          simp only [List.cons_append, List.append_assoc],
        appendCycle]
      rfl

end SchubertIntersections
