import SchubertSandwich.Permutations.Statistics.TwoCoverWeightsCycles
import Mathlib.GroupTheory.Perm.Support

/-! # Three-position two-swap factorizations

Minimality puts every factor's endpoints inside the unique three-point orbit.
The sorted first edge is therefore one of its three pairs, and cancellation
determines the second edge. Inversion gives the opposite cyclic orientation.
-/

namespace Schubert.FinPermutation

open Equiv Equiv.Perm SchubertIntersections

/-- The common-left and middle factorizations give the same three-cycle. -/
theorem twoSwap_triple_left_eq {n : ℕ} (a b c : Fin n) (hab : a < b) (hbc : b < c) :
    swap a b * swap b c = swap a c * swap a b := by
  have habne := hab.ne
  have hbcne := hbc.ne
  have hacne := (lt_trans hab hbc).ne
  have hbane := hab.ne.symm
  have hcbne := hbc.ne.symm
  have hcane := (lt_trans hab hbc).ne.symm
  ext x
  by_cases h1 : x = a
  · subst x
    simp_all [Perm.mul_apply, swap_apply_def]
  by_cases h2 : x = b
  · subst x
    simp_all [Perm.mul_apply, swap_apply_def]
  by_cases h3 : x = c
  · subst x
    simp_all [Perm.mul_apply, swap_apply_def]
  simp_all [Perm.mul_apply, swap_apply_def]

/-- The common-right and middle factorizations give the same three-cycle. -/
theorem twoSwap_triple_right_eq {n : ℕ} (a b c : Fin n) (hab : a < b) (hbc : b < c) :
    swap a b * swap b c = swap b c * swap a c := by
  have habne := hab.ne
  have hbcne := hbc.ne
  have hacne := (lt_trans hab hbc).ne
  have hbane := hab.ne.symm
  have hcbne := hbc.ne.symm
  have hcane := (lt_trans hab hbc).ne.symm
  ext x
  by_cases h1 : x = a
  · subst x
    simp_all [Perm.mul_apply, swap_apply_def]
  by_cases h2 : x = b
  · subst x
    simp_all [Perm.mul_apply, swap_apply_def]
  by_cases h3 : x = c
  · subst x
    simp_all [Perm.mul_apply, swap_apply_def]
  simp_all [Perm.mul_apply, swap_apply_def]

/-- Every first factor of a three-cycle is one of the three sorted endpoint pairs. -/
theorem twoSwap_triple_first {n : ℕ} (a b c : Fin n) (p q : Fin n × Fin n)
    (hab : a < b) (hbc : b < c) (hp : p.1 < p.2) (hq : q.1 < q.2)
    (hprod : swap p.1 p.2 * swap q.1 q.2 = swap a b * swap b c) :
    p = (a, b) ∨ p = (a, c) ∨ p = (b, c) := by
  rcases p with ⟨x, y⟩
  have hne : (a, b) ≠ (b, c) := fun h => hab.ne (congrArg Prod.fst h)
  have hcycle := twoSwap_factor_sameCycle (a, b) (b, c) (x, y) q
    hab hbc hne hp hq hprod
  have hsupp : (swap a b * swap b c).support = {a, b, c} := by
    apply support_swap_mul_swap
    simp [List.nodup_cons, hab.ne, hbc.ne, (lt_trans hab hbc).ne]
  have hx : x ∈ ({a, b, c} : Finset (Fin n)) := by
    rw [← hsupp]
    exact mem_support.mpr (fun hfix => hp.ne (hcycle.eq_of_left hfix))
  have hy : y ∈ ({a, b, c} : Finset (Fin n)) := by
    rw [← hsupp]
    exact mem_support.mpr (fun hfix => hp.ne (hcycle.eq_of_right hfix))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all <;> omega

/-- A forward three-cycle has exactly its three ordered two-transposition factorizations. -/
theorem twoSwap_triple_factors {n : ℕ} (a b c : Fin n) (p q : Fin n × Fin n)
    (hab : a < b) (hbc : b < c) (hp : p.1 < p.2) (hq : q.1 < q.2)
    (hprod : swap p.1 p.2 * swap q.1 q.2 = swap a b * swap b c) :
    (p = (a, b) ∧ q = (b, c)) ∨
      (p = (a, c) ∧ q = (a, b)) ∨ (p = (b, c) ∧ q = (a, c)) := by
  rcases twoSwap_triple_first a b c p q hab hbc hp hq hprod with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, ordered_swap_injective hq hbc (mul_left_cancel hprod)⟩
  · exact Or.inr (Or.inl ⟨rfl, ordered_swap_injective hq hab
      (mul_left_cancel (hprod.trans (twoSwap_triple_left_eq a b c hab hbc)))⟩)
  · exact Or.inr (Or.inr ⟨rfl, ordered_swap_injective hq (lt_trans hab hbc)
      (mul_left_cancel (hprod.trans (twoSwap_triple_right_eq a b c hab hbc)))⟩)

end Schubert.FinPermutation
