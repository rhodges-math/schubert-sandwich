import SchubertSandwich.Permutations.Statistics.TwoCoverWeightsArithmetic
import SchubertSandwich.Permutations.Statistics.TwoCoverWeightsPaths
import Mathlib.Data.Fintype.BigOperators

/-! # The weighted sum on three-position intervals

The group factorization and gap-free diamond leave exactly two increasing paths.
Their cut weights either cancel or add to twice the column crossing indicator.
-/

namespace Schubert.FinPermutation

open Equiv Equiv.Perm
open scoped BigOperators

/-- An enumeration by two distinct increasing paths determines the complete weighted sum. -/
theorem twoCover_sum_of_two {n : ℕ} (cut : Fin (n - 1)) (u w : Perm (Fin n))
    (A B : (Fin n × Fin n) × (Fin n × Fin n)) (hne : A ≠ B)
    (hA : TwoCoverPath u w A.1 A.2) (hB : TwoCoverPath u w B.1 B.2)
    (hall : ∀ e f, TwoCoverPath u w e f → (e, f) = A ∨ (e, f) = B) :
    (∑ e : Fin n × Fin n, ∑ f : Fin n × Fin n,
      if TwoCoverPath u w e f then twoCoverWeight cut e f else 0) =
      twoCoverWeight cut A.1 A.2 + twoCoverWeight cut B.1 B.2 := by
  classical
  let g : (Fin n × Fin n) × (Fin n × Fin n) → ℤ :=
    fun ef => if TwoCoverPath u w ef.1 ef.2 then twoCoverWeight cut ef.1 ef.2 else 0
  have hsum : (∑ ef, g ef) = g A + g B := by
    apply Finset.sum_eq_add_of_mem A B (Finset.mem_univ _) (Finset.mem_univ _) hne
    intro ef _ hnot
    have hfalse : ¬TwoCoverPath u w ef.1 ef.2 := by
      intro h
      exact (hall ef.1 ef.2 h).elim hnot.1 hnot.2
    simp only [g, hfalse, ite_false]
  rw [Fintype.sum_prod_type] at hsum
  simpa only [g, hA, hB, ite_true] using hsum

/-- The common-left three-position interval has cancelling total cut weight. -/
theorem twoCover_sum_left {n : ℕ} (cut : Fin (n - 1)) (u : Perm (Fin n)) (a b c : Fin n)
    (hab : a < b) (hbc : b < c)
    (hmid : UpwardSwap u (a, b) ∧ UpwardSwap (u * swap a b) (b, c))
    (hleft : UpwardSwap u (a, c) ∧ UpwardSwap (u * swap a c) (a, b)) :
    (∑ e : Fin n × Fin n, ∑ f : Fin n × Fin n,
      if TwoCoverPath u ((u * swap a b) * swap b c) e f then twoCoverWeight cut e f else 0) =
      0 := by
  have hA : TwoCoverPath u ((u * swap a b) * swap b c) (a, b) (b, c) :=
    ⟨hmid.1, hmid.2, rfl⟩
  have hB : TwoCoverPath u ((u * swap a b) * swap b c) (a, c) (a, b) := by
    refine ⟨hleft.1, hleft.2, ?_⟩
    simpa only [mul_assoc] using congrArg (fun T : Perm (Fin n) => u * T)
      (twoSwap_triple_left_eq a b c hab hbc)
  have hne : ((a, b), (b, c)) ≠ ((a, c), (a, b)) :=
    fun h => hbc.ne (congrArg (fun ef : (Fin n × Fin n) × (Fin n × Fin n) => ef.1.2) h)
  have hall (e f : Fin n × Fin n)
      (h : TwoCoverPath u ((u * swap a b) * swap b c) e f) :
      (e, f) = ((a, b), (b, c)) ∨ (e, f) = ((a, c), (a, b)) := by
    rcases (twoCoverPath_left_iff u a b c hab hbc hleft e f).mp h with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [twoCover_sum_of_two cut u _ _ _ hne hA hB hall]
  simpa only [add_comm, twoCoverWeight_comm] using twoCoverWeight_left_cancel cut a b c hab hbc

/-- The common-right interval has total weight two exactly at its column crossing cut. -/
theorem twoCover_sum_right {n : ℕ} (cut : Fin (n - 1)) (u : Perm (Fin n)) (a b c : Fin n)
    (hab : a < b) (hbc : b < c)
    (hmid : UpwardSwap u (a, b) ∧ UpwardSwap (u * swap a b) (b, c))
    (hright : UpwardSwap u (b, c) ∧ UpwardSwap (u * swap b c) (a, c)) :
    (∑ e : Fin n × Fin n, ∑ f : Fin n × Fin n,
      if TwoCoverPath u ((u * swap a b) * swap b c) e f then twoCoverWeight cut e f else 0) =
      if b.val ≤ cut.val ∧ cut.val < c.val then 2 else 0 := by
  have hA : TwoCoverPath u ((u * swap a b) * swap b c) (a, b) (b, c) :=
    ⟨hmid.1, hmid.2, rfl⟩
  have hB : TwoCoverPath u ((u * swap a b) * swap b c) (b, c) (a, c) := by
    refine ⟨hright.1, hright.2, ?_⟩
    simpa only [mul_assoc] using congrArg (fun T : Perm (Fin n) => u * T)
      (twoSwap_triple_right_eq a b c hab hbc)
  have hne : ((a, b), (b, c)) ≠ ((b, c), (a, c)) :=
    fun h => hab.ne (congrArg (fun ef : (Fin n × Fin n) × (Fin n × Fin n) => ef.1.1) h)
  have hall (e f : Fin n × Fin n)
      (h : TwoCoverPath u ((u * swap a b) * swap b c) e f) :
      (e, f) = ((a, b), (b, c)) ∨ (e, f) = ((b, c), (a, c)) := by
    rcases (twoCoverPath_right_iff u a b c hab hbc hright e f).mp h with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [twoCover_sum_of_two cut u _ _ _ hne hA hB hall]
  simpa only [add_comm, twoCoverWeight_comm] using twoCoverWeight_right_twice cut a b c hab hbc

end Schubert.FinPermutation
