import SchubertSandwich.Permanents.SignedPermanentEncoding
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic

/-! # A modulus for replacing signed weights

Every permanent summand is a product of finitely many fitting signed entries.
A single power of two exceeding twice the permanent bound suffices to recover its sign.
-/

namespace Permanents

open Encodings LinearProgramming
open scoped BigOperators

/-- The number of bits in the selected modulus's residue word. -/
def signedModulusExponent (code : List Bool) : ℕ :=
  let n := weightedOrder code
  n * n + weightedWidth code * n + 2

/-- Reduce signed entries to their least nonnegative residues. -/
def signedModulusEntries (code : List Bool) :
    Matrix (Fin (weightedOrder code)) (Fin (weightedOrder code)) ℕ :=
  fun i j => residue (signedModulusExponent code) (signedEntry code i.val j.val)

private theorem signed_entry_bound (code : List Bool) (i j : ℕ) :
    |signedEntry code i j| ≤ (2 : ℤ) ^ weightedWidth code := by
  let digits := (weightedWordAt code i j).drop 1
  have hlen : digits.length ≤ weightedWidth code := by
    dsimp only [digits]
    rw [List.length_drop, weightedWordAt, length_blockOf]
    exact Nat.sub_le _ _
  have hnat : signedEntryMagnitude code i j ≤ 2 ^ weightedWidth code :=
    ((Complexity.binValLE_lt digits).le).trans (Nat.pow_le_pow_right (by decide) hlen)
  have hcast : (signedEntryMagnitude code i j : ℤ) ≤ (2 : ℤ) ^ weightedWidth code := by
    exact_mod_cast hnat
  unfold signedEntry
  split_ifs <;> simpa only [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)] using hcast

private theorem abs_permanent_le_power {n w : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, |A i j| ≤ (2 : ℤ) ^ w) :
    |Matrix.permanent A| ≤ (2 : ℤ) ^ (n * n + w * n) := by
  have hfactorial : n.factorial ≤ 2 ^ (n * n) := by
    calc
      n.factorial ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n)).le n
      _ = _ := (pow_mul _ _ _).symm
  unfold Matrix.permanent
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), |∏ i, A (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (2 : ℤ) ^ (w * n) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Finset.abs_prod]
      calc
        _ ≤ ∏ _i : Fin n, (2 : ℤ) ^ w :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hA _ _)
        _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    _ = (n.factorial : ℤ) * (2 : ℤ) ^ (w * n) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
    _ ≤ _ := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfactorial) (by positivity)

/-- The signed permanent fits strictly inside the signed modulus range. -/
theorem signedPermanent_fits_modulus (code : List Bool) :
    Fits (signedModulusExponent code) (Matrix.permanent (signedMatrixEntries code)) := by
  apply fits_of_abs_le_two_pow
    (abs_permanent_le_power (signedMatrixEntries code) fun i j =>
      signed_entry_bound code i.val j.val)
  rfl

/-- Reducing the entries preserves the permanent modulo the selected power of two. -/
theorem signedModulusEntries_permanent_modEq (code : List Bool) :
    ((Matrix.permanent (signedModulusEntries code) : ℕ) : ℤ) ≡
      Matrix.permanent (signedMatrixEntries code) [ZMOD 2 ^ signedModulusExponent code] := by
  let N := 2 ^ signedModulusExponent code
  have hentry (i j : Fin (weightedOrder code)) :
      (signedModulusEntries code i j : ZMod N) = (signedMatrixEntries code i j : ZMod N) := by
    rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff]
    change (residue (signedModulusExponent code) (signedEntry code i.val j.val) : ℤ) ≡
      signedEntry code i.val j.val [ZMOD (N : ℤ)]
    rw [residue_cast]
    exact Int.mod_modEq _ _
  have hcast : (((Matrix.permanent (signedModulusEntries code) : ℕ) : ℤ) : ZMod N) =
      ((Matrix.permanent (signedMatrixEntries code) : ℤ) : ZMod N) := by
    push_cast [Matrix.permanent]
    exact Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ => hentry (σ i) i
  have hm := (ZMod.intCast_eq_intCast_iff _ _ N).mp hcast
  simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using hm

/-- The single residue word of the unsigned permanent is also the signed permanent's word. -/
theorem signedModulusEntries_permanent_word (code : List Bool) :
    word (signedModulusExponent code) ((Matrix.permanent (signedModulusEntries code) : ℕ) : ℤ) =
      word (signedModulusExponent code) (Matrix.permanent (signedMatrixEntries code)) := by
  apply eq_word_iff.mpr
  refine ⟨length_word _ _, ?_⟩
  rw [binValLE_word, residue_cast]
  exact (Int.mod_modEq _ _).trans (signedModulusEntries_permanent_modEq code)

end Permanents
