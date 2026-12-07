import SchubertSandwich.Permutations.Statistics.TranspositionCyclesJoin
import Mathlib.Dynamics.PeriodicPts.Defs

/-! # Splitting one cycle

The first forward segment from one endpoint to the other closes after the swap. It omits
the first endpoint, so the two new endpoint cycles are different. Undoing the swap then
joins them and gives the increase by one.
-/

namespace SchubertIntersections

open Equiv Equiv.Perm

/-- Swapping distinct points in one cycle separates them into two new cycles. -/
theorem not_sameCycle_swap_split {α : Type*} [Finite α] [DecidableEq α]
    (f : Perm α) (x y : α) (hne : x ≠ y) (hxy : SameCycle f x y) :
    ¬ SameCycle (f * swap x y) x y := by
  classical
  have hreach : ∃ k : ℕ, 0 < k ∧ (f ^ k) x = y := by
    obtain ⟨k, hk⟩ := hxy.exists_nat_pow_eq
    refine ⟨k, ?_, hk⟩
    by_contra h
    have hk0 : k = 0 := by omega
    subst k
    exact hne hk
  let N := Nat.find hreach
  have hN : 0 < N ∧ (f ^ N) x = y := Nat.find_spec hreach
  have hnoty (k : ℕ) (hk : 0 < k) (hkN : k < N) : (f ^ k) x ≠ y := by
    intro heq
    have := Nat.find_min' hreach (show 0 < k ∧ (f ^ k) x = y from ⟨hk, heq⟩)
    omega
  have hnotx (k : ℕ) (hk : 0 < k) (hkN : k < N) : (f ^ k) x ≠ x := by
    intro heq
    have hshort : (f ^ (N - k)) x = y := by
      calc
        (f ^ (N - k)) x = (f ^ (N - k)) ((f ^ k) x) := by rw [heq]
        _ = (f ^ N) x := by rw [← mul_apply, ← pow_add, Nat.sub_add_cancel hkN.le]
        _ = y := hN.2
    have := Nat.find_min' hreach
      (show 0 < N - k ∧ (f ^ (N - k)) x = y from ⟨by omega, hshort⟩)
    omega
  have hpath : ∀ k : ℕ, 0 < k → k ≤ N →
      ((f * swap x y) ^ k) y = (f ^ k) x := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro hk hkN
      by_cases hk0 : k = 0
      · subst k
        simp
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        rw [pow_succ', mul_apply, ih hkpos (by omega), mul_apply,
          swap_apply_of_ne_of_ne (hnotx k hkpos (by omega))
            (hnoty k hkpos (by omega)), ← mul_apply, ← pow_succ']
  have hperiod : Function.IsPeriodicPt (f * swap x y) N y := by
    change ((f * swap x y)^[N]) y = y
    rw [← Equiv.Perm.coe_pow]
    exact (hpath N hN.1 le_rfl).trans hN.2
  intro hnew
  obtain ⟨k, hk⟩ := hnew.symm.exists_nat_pow_eq
  have hmod : ((f * swap x y) ^ (k % N)) y = x := by
    have := hperiod.iterate_mod_apply k
    simpa only [← Equiv.Perm.coe_pow, hk] using this
  have hkN : k % N < N := Nat.mod_lt _ hN.1
  by_cases hk0 : k % N = 0
  · rw [hk0] at hmod
    exact hne hmod.symm
  · rw [hpath _ (Nat.pos_of_ne_zero hk0) hkN.le] at hmod
    exact hnotx _ (Nat.pos_of_ne_zero hk0) hkN hmod

/-- A transposition within one cycle increases the total number of cycles by one. -/
theorem cycleCount_swap_split {α : Type*} [Finite α] [DecidableEq α]
    (f : Perm α) (x y : α) (hne : x ≠ y) (hxy : SameCycle f x y) :
    permutationCycleCount (f * swap x y) = permutationCycleCount f + 1 := by
  have h := cycleCount_swap_join (f * swap x y) x y
    (not_sameCycle_swap_split f x y hne hxy)
  simpa only [mul_assoc, swap_mul_self, mul_one] using h.symm

/-- At each nontrivial swap the cycle count changes by exactly one. -/
theorem cycleCount_swap_step {α : Type*} [Finite α] [DecidableEq α]
    (f : Perm α) (x y : α) (hne : x ≠ y) :
    (SameCycle f x y ∧
      permutationCycleCount (f * swap x y) = permutationCycleCount f + 1) ∨
    (¬ SameCycle f x y ∧
      permutationCycleCount (f * swap x y) + 1 = permutationCycleCount f) := by
  classical
  by_cases h : SameCycle f x y
  · exact Or.inl ⟨h, cycleCount_swap_split f x y hne h⟩
  · exact Or.inr ⟨h, cycleCount_swap_join f x y h⟩

end SchubertIntersections
