import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin

/-! # A bounded orbit test for a single nontrivial cycle

The numerical orbit clips arbitrary vector entries to the finite index
range. On a permutation vector this changes no entry. One moved point
reaches all moved points in fewer than the rank many steps exactly when
the permutation is one nontrivial cycle.
-/

namespace Encodings

/-- Iterate a total clipped finite-vector map from a clipped starting index. -/
def finitePermutationOrbit (n : ℕ) (values : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => min x (n - 1)
  | k + 1 => min (values (finitePermutationOrbit n values x k)) (n - 1)

/-- Every numerical orbit value lies below its total clipping bound. -/
theorem finitePermutationOrbit_le (n : ℕ) (values : ℕ → ℕ) (x k : ℕ) :
    finitePermutationOrbit n values x k ≤ n - 1 := by
  cases k <;> exact Nat.min_le_right _ _

/-- A support-size check and bounded reachability from one moved index. -/
def OneCycleOfSize (n size : ℕ) (values : ℕ → ℕ) : Prop :=
  ((Finset.range n).filter (fun i => values i ≠ i)).card = size ∧
    ∃ x : Fin n, values x.val ≠ x.val ∧
      ∀ y : Fin n, values y.val ≠ y.val →
        ∃ k : Fin n, finitePermutationOrbit n values x.val k.val = y.val

/-- The bounded support-size and orbit-reachability test is decidable. -/
instance (n size : ℕ) (values : ℕ → ℕ) : Decidable (OneCycleOfSize n size values) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- On permutation vectors the numerical orbit is the corresponding permutation power. -/
theorem finitePermutationOrbit_eq_pow {n : ℕ} (p : Equiv.Perm (Fin n))
    (values : ℕ → ℕ) (hvalues : ∀ i : Fin n, values i.val = (p i).val)
    (x : Fin n) (k : ℕ) :
    finitePermutationOrbit n values x.val k = ((p ^ k) x).val := by
  induction k with
  | zero =>
      simp only [finitePermutationOrbit, pow_zero, Equiv.Perm.one_apply]
      exact min_eq_left (by omega)
  | succ k ih =>
      rw [finitePermutationOrbit, ih, hvalues, pow_succ', Equiv.Perm.mul_apply]
      exact min_eq_left (by have := (p ((p ^ k) x)).is_lt; omega)

/-- Counting moved numerical entries gives the finite permutation's support size. -/
theorem finitePermutation_support_count {n : ℕ} (p : Equiv.Perm (Fin n))
    (values : ℕ → ℕ) (hvalues : ∀ i : Fin n, values i.val = (p i).val) :
    ((Finset.range n).filter (fun i => values i ≠ i)).card = p.support.card := by
  classical
  rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
  have he : (fun i : Fin n => if values i.val ≠ i.val then (1 : ℕ) else 0) =
      (fun i : Fin n => if p i ≠ i then (1 : ℕ) else 0) := by
    funext i
    rw [hvalues]
    exact ite_congr (propext (not_congr Fin.val_inj)) (fun _ => rfl) (fun _ => rfl)
  rw [he, ← Finset.card_filter]
  congr 1

/-- The bounded test recognizes exactly one nontrivial cycle with the prescribed support size. -/
theorem oneCycleOfSize_iff {n : ℕ} (p : Equiv.Perm (Fin n)) (values : ℕ → ℕ)
    (hvalues : ∀ i : Fin n, values i.val = (p i).val) (size : ℕ) :
    OneCycleOfSize n size values ↔ p.IsCycle ∧ p.support.card = size := by
  classical
  rw [OneCycleOfSize, finitePermutation_support_count p values hvalues]
  constructor
  · rintro ⟨hcard, x, hx, hreach⟩
    have hx' : p x ≠ x := fun h => hx (by rw [hvalues, h])
    refine ⟨⟨x, hx', ?_⟩, hcard⟩
    intro y hy
    obtain ⟨k, hk⟩ := hreach y (by rw [hvalues]; exact Fin.val_injective.ne hy)
    rw [finitePermutationOrbit_eq_pow p values hvalues] at hk
    refine ⟨(k.val : ℤ), ?_⟩
    rw [zpow_natCast]
    exact Fin.ext hk
  · rintro ⟨hcycle, hcard⟩
    obtain ⟨x, hx, hsame⟩ := hcycle
    have hcycle : p.IsCycle := ⟨x, hx, hsame⟩
    refine ⟨hcard, x, by rw [hvalues]; exact Fin.val_injective.ne hx, ?_⟩
    intro y hy
    have hy' : p y ≠ y := fun h => hy (by rw [hvalues, h])
    obtain ⟨k, hk, heq⟩ := (hcycle.sameCycle hx hy').exists_pow_eq'
    have hkn : k < n := by
      rw [hcycle.orderOf] at hk
      exact hk.trans_le (by simpa only [Fintype.card_fin] using p.support.card_le_univ)
    refine ⟨⟨k, hkn⟩, ?_⟩
    rw [finitePermutationOrbit_eq_pow p values hvalues, heq]

end Encodings
