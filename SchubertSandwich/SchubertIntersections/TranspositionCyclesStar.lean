import SchubertSandwich.SchubertIntersections.TranspositionCyclesStarSplit

/-! # Ordered choices in successive cycle splits

The choices from successive splits at the same point are a sublist of the original
remaining cyclic order. A separated prefix is preserved pointwise by all subsequent
transpositions at the common point.
-/

namespace SchubertIntersections

open Equiv Equiv.Perm

/-- Split the current cycle containing the common position at each selected position. -/
def StarSplits {α : Type*} [DecidableEq α] (h : α) : Perm α → List α → Prop
  | _, [] => True
  | f, x :: xs => x ≠ h ∧ SameCycle f h x ∧ StarSplits h (f * swap h x) xs

private theorem mem_active_of_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    {h a : α} {tail : List α} {outside : Perm α}
    (hfix : ∀ y ∈ h :: tail, outside y = y)
    (ha : SameCycle (outside * (h :: tail).formPerm) h a) : a ∈ h :: tail := by
  obtain ⟨k, hk⟩ := ha.exists_nat_pow_eq
  rw [← hk]
  clear hk ha
  induction k with
  | zero =>
    change h ∈ h :: tail
    exact List.mem_cons_self ..
  | succ k ih =>
    rw [pow_succ', mul_apply, mul_apply, hfix _ (List.formPerm_apply_mem_of_mem ih)]
    exact List.formPerm_apply_mem_of_mem ih

private theorem separated_disjoint {α : Type*} {h x : α} {left right : List α}
    (hn : (h :: (left ++ x :: right)).Nodup) :
    ∀ y ∈ left ++ [x], y ∉ h :: right := by
  have hh := (List.nodup_cons.mp hn).1
  obtain ⟨_, hr, hcross⟩ := List.nodup_append.mp (List.nodup_cons.mp hn).2
  intro y hy hy'
  rcases List.mem_append.mp hy with hm | hm
  · rcases List.mem_cons.mp hy' with he | hr'
    · exact hh (he ▸ List.mem_append_left _ hm)
    · exact hcross _ hm _ (List.mem_cons_of_mem _ hr') rfl
  · obtain rfl := List.mem_singleton.mp hm
    rcases List.mem_cons.mp hy' with he | hr'
    · exact hh (he ▸ List.mem_append_right _ (List.mem_cons_self ..))
    · exact (List.nodup_cons.mp hr).1 hr'

/-- After a split, the removed prefix joins the outside permutation and fixes the remaining list. -/
theorem starSplit_advance {α : Type*} [DecidableEq α] {h x : α} {left right : List α}
    {outside : Perm α} (hn : (h :: (left ++ x :: right)).Nodup)
    (hfix : ∀ y ∈ h :: (left ++ x :: right), outside y = y) :
    (outside * (h :: (left ++ x :: right)).formPerm) * swap h x =
        (outside * (left ++ [x]).formPerm) * (h :: right).formPerm ∧
      ∀ y ∈ h :: right, (outside * (left ++ [x]).formPerm) y = y := by
  refine ⟨?_, ?_⟩
  · rw [mul_assoc, formPerm_mul_swap_star h left x right hn, ← mul_assoc]
  · intro y hy
    rw [mul_apply, List.formPerm_apply_of_notMem (fun hy' => separated_disjoint hn y hy' hy)]
    apply hfix
    rcases List.mem_cons.mp hy with he | hm
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons.mpr (Or.inr (List.mem_append_right _ (List.mem_cons_of_mem _ hm)))

/-- Consecutive splitting choices occur in strict order in the original cyclic list. -/
theorem starSplits_sublist {α : Type*} [Finite α] [DecidableEq α] (h : α)
    (choices : List α) {l : List α} {outside : Perm α} (hn : (h :: l).Nodup)
    (hfix : ∀ y ∈ h :: l, outside y = y)
    (hs : StarSplits h (outside * (h :: l).formPerm) choices) :
    List.Sublist choices l := by
  induction choices generalizing l outside with
  | nil => exact List.nil_sublist _
  | cons x xs ih =>
    obtain ⟨hxh, horbit, hs⟩ := hs
    have hx : x ∈ l :=
      (List.mem_cons.mp (mem_active_of_sameCycle hfix horbit)).resolve_left hxh
    obtain ⟨left, right, rfl⟩ := List.append_of_mem hx
    obtain ⟨he, hf⟩ := starSplit_advance hn hfix
    have hSub : List.Sublist (h :: right) (h :: (left ++ x :: right)) :=
      (List.sublist_append_right (left ++ [x]) right |>.cons_cons h).trans
        (by rw [List.append_assoc, List.singleton_append])
    rw [he] at hs
    have hxs := ih (hn.sublist hSub) hf hs
    exact (hxs.cons_cons x).trans (List.sublist_append_right left (x :: right))

end SchubertIntersections
