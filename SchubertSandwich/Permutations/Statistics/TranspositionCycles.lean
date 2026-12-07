import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Quotient

/-! # Cycles under transpositions

Cycle classes include the singleton classes of fixed points. Right multiplication by a
transposition joins two distinct classes or splits a single class into two.
-/

namespace SchubertIntersections

open Equiv Equiv.Perm

/-- Number of permutation orbits, including every fixed point as a singleton orbit. -/
noncomputable def permutationCycleCount {α : Type*} (f : Perm α) : ℕ :=
  Nat.card (Quotient (SameCycle.setoid f))

/-- The ordered product of the transpositions recorded in a finite edge family. -/
def transpositionProduct {n m : ℕ} (edges : Fin m → Fin n × Fin n) : Perm (Fin n) :=
  (List.ofFn (fun i => swap (edges i).1 (edges i).2)).prod

/-- Conjugation carries every cycle class to the corresponding relabeled cycle class. -/
noncomputable def cycleClassConjugation {α : Type*} (f g : Perm α) :
    Quotient (SameCycle.setoid f) ≃ Quotient (SameCycle.setoid (g * f * g⁻¹)) :=
  Quotient.congr g (fun a b => by
    change SameCycle f a b ↔ SameCycle (g * f * g⁻¹) (g a) (g b)
    rw [sameCycle_conj]
    change SameCycle f a b ↔ SameCycle f (g.symm (g a)) (g.symm (g b))
    simp only [symm_apply_apply])

/-- Relabeling a permutation preserves the number of its cycles. -/
@[simp] theorem permutationCycleCount_conj {α : Type*} (f g : Perm α) :
    permutationCycleCount (g * f * g⁻¹) = permutationCycleCount f :=
  (Nat.card_congr (cycleClassConjugation f g)).symm

/-- An involution has only singleton or two-element orbits. -/
theorem sameCycle_involution_iff {α : Type*} (f : Perm α)
    (hf : ∀ x, f (f x) = x) (x y : α) :
    SameCycle f x y ↔ y = x ∨ y = f x := by
  have htwo : f ^ (2 : ℕ) = 1 := by ext z; simpa [pow_two] using hf z
  constructor
  · rintro ⟨i, hi⟩
    have hmod : i % 2 = 0 ∨ i % 2 = 1 := by omega
    rw [zpow_eq_zpow_emod' i htwo] at hi
    norm_num only [Nat.cast_ofNat] at hi
    rcases hmod with h | h
    · rw [h] at hi
      exact Or.inl hi.symm
    · rw [h, zpow_one] at hi
      exact Or.inr hi.symm
  · rintro (rfl | rfl)
    · exact SameCycle.rfl
    · exact sameCycle_apply_right.mpr SameCycle.rfl

/-- A relation containing every forward step contains the whole finite permutation orbit. -/
theorem sameCycle_transfer {α : Type*} [Finite α] (f g : Perm α)
    (hstep : ∀ z, SameCycle g z (f z)) {x y : α} (h : SameCycle f x y) :
    SameCycle g x y := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  have hpow : ∀ k : ℕ, SameCycle g x ((f ^ k) x) := by
    intro k
    induction k with
    | zero => exact SameCycle.rfl
    | succ k ih =>
      rw [pow_succ', mul_apply]
      exact ih.trans (hstep _)
  exact hpow k

/-- Swapping two different cycles makes the swapped endpoints lie in the same new cycle. -/
theorem sameCycle_swap_join {α : Type*} [Finite α] [DecidableEq α]
    (f : Perm α) (x y : α) (hxy : ¬ SameCycle f x y) :
    SameCycle (f * swap x y) x y := by
  classical
  have hperiod : ∃ k : ℕ, 0 < k ∧ (f ^ k) x = x := by
    exact ⟨orderOf f, orderOf_pos f, by simp⟩
  let N := Nat.find hperiod
  have hN : 0 < N ∧ (f ^ N) x = x := Nat.find_spec hperiod
  have hminimal (k : ℕ) (hk : 0 < k) (hkN : k < N) : (f ^ k) x ≠ x := by
    intro heq
    have := Nat.find_min' hperiod (show 0 < k ∧ (f ^ k) x = x from ⟨hk, heq⟩)
    omega
  have hnoty (k : ℕ) : (f ^ k) x ≠ y := by
    intro heq
    exact hxy ⟨k, by simpa using heq⟩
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
          swap_apply_of_ne_of_ne (hminimal k hkpos (by omega)) (hnoty k),
          ← mul_apply, ← pow_succ']
  exact (show SameCycle (f * swap x y) y x from
    ⟨N, by simpa only [zpow_natCast, hN.2] using hpath N hN.1 le_rfl⟩).symm

/-- After joining distinct cycles, every old cycle remains inside one new cycle. -/
theorem sameCycle_le_swap_join {α : Type*} [Finite α] [DecidableEq α]
    (f : Perm α) (x y : α) (hxy : ¬ SameCycle f x y) {a b : α}
    (hab : SameCycle f a b) : SameCycle (f * swap x y) a b := by
  apply sameCycle_transfer f (f * swap x y) _ hab
  intro z
  have hj := sameCycle_swap_join f x y hxy
  by_cases hx : z = x
  · subst z
    exact hj.trans (by simpa using (sameCycle_apply_right.mpr
      (SameCycle.rfl : SameCycle (f * swap x y) y y)))
  by_cases hy : z = y
  · subst z
    exact hj.symm.trans (by simpa using (sameCycle_apply_right.mpr
      (SameCycle.rfl : SameCycle (f * swap x y) x x)))
  simpa [swap_apply_of_ne_of_ne hx hy] using
    (sameCycle_apply_right.mpr (SameCycle.rfl : SameCycle (f * swap x y) z z))

end SchubertIntersections
