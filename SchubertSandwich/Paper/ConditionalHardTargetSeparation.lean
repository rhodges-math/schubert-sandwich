import SchubertSandwich.Paper.ConditionalTargetSelection
import Complexitylib.Classes.Containments.Internal.WitnessEnum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Separation by the hardness of the encoded truth table -/

noncomputable section

namespace Sandwich

open Complexity RelativizedClasses Schubert.FinPermutation

private theorem linear_le_pow_two (H k : ℕ) (hk : 4 * H ≤ k) :
    H * (k + 1) ≤ 2 ^ k := by
  have hbase : H * (4 * H + 1) ≤ 2 ^ (4 * H) := by
    have hb := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := 2 * H))
    calc
      _ ≤ (2 * H + 1) ^ 2 := by nlinarith
      _ ≤ (2 ^ (2 * H)) ^ 2 := Nat.pow_le_pow_left hb 2
      _ = _ := by rw [← pow_mul, show 2 * H * 2 = 4 * H by ring]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j with
  | zero => simpa using hbase
  | succ j ih =>
    rw [show 4 * H + (j + 1) = (4 * H + j) + 1 by omega, pow_succ]
    calc
      _ ≤ (H * (4 * H + j + 1)) * 2 := by
        have ht := Nat.mul_le_mul_left H
          (show 4 * H + j + 1 + 1 ≤ (4 * H + j + 1) * 2 by omega)
        simpa [Nat.mul_assoc] using ht
      _ ≤ _ := Nat.mul_le_mul_right 2 ih

private theorem clog_mul_le_size {H n : ℕ} (hH : 0 < H) (hn : 2 ^ (4 * H) < n) :
    H * Nat.clog 2 n ≤ n := by
  have hclog := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hn
  have hpos : 0 < Nat.clog 2 n := by omega
  have hb := linear_le_pow_two H (Nat.clog 2 n - 1) (by omega)
  rw [Nat.sub_add_cancel hpos] at hb
  exact hb.trans (Nat.pow_lt_of_lt_clog (by omega)).le

/-- The eventual circuit-size comparison in (6.8). -/
def ConditionalCircuitUpper : Prop :=
  ∀ (C : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
    let ell := ⌈((C : ℝ) + 1) / δ⌉₊ * Nat.clog 2 n
    let L : ℕ := 2 ^ ell
    (n + ell) ^ C ≤ (2 * n) ^ C ∧ (2 * n) ^ C < n ^ (C + 1) ∧
      (n : ℝ) ^ (C + 1) ≤ (L : ℝ) ^ δ

/-- The ceiling in the selected length supplies the exact real-exponent comparison. -/
theorem hardTarget_circuit_upper : ConditionalCircuitUpper := by
  intro C δ hδ
  let H := ⌈((C : ℝ) + 1) / δ⌉₊
  have hH : 0 < H := Nat.ceil_pos.mpr (div_pos (by positivity) hδ)
  refine ⟨2 ^ (4 * H + C) + 1, fun n hn => ?_⟩
  let ell := H * Nat.clog 2 n
  let L : ℕ := 2 ^ ell
  change (n + ell) ^ C ≤ (2 * n) ^ C ∧ (2 * n) ^ C < n ^ (C + 1) ∧
    (n : ℝ) ^ (C + 1) ≤ (L : ℝ) ^ δ
  have hlarge : 2 ^ (4 * H + C) < n := hn
  have hc : ell ≤ n := clog_mul_le_size hH
    ((Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_add_right _ _)).trans_lt hlarge)
  have hbelow : 2 ^ C < n :=
    (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_add_left _ _)).trans_lt hlarge
  have hnpos : 0 < n := (Nat.zero_le _).trans_lt hbelow
  refine ⟨Nat.pow_le_pow_left (by omega) C, ?_, ?_⟩
  · calc
      (2 * n) ^ C = 2 ^ C * n ^ C := mul_pow _ _ _
      _ < n * n ^ C := Nat.mul_lt_mul_of_pos_right hbelow (Nat.pow_pos hnpos)
      _ = n ^ (C + 1) := (pow_succ' _ _).symm
  · have hnexp : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
    have hceil : (C : ℝ) + 1 ≤ (H : ℝ) * δ :=
      (div_le_iff₀ hδ).mp (Nat.le_ceil _)
    have hexp : (Nat.clog 2 n : ℝ) * ↑(C + 1 : ℕ) ≤ (ell : ℝ) * δ := by
      unfold ell
      push_cast
      calc
        _ ≤ (Nat.clog 2 n : ℝ) * ((H : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg _)
        _ = _ := by ring
    calc
      (n : ℝ) ^ (C + 1) ≤ ((2 : ℝ) ^ Nat.clog 2 n) ^ (C + 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hnexp _
      _ = (2 : ℝ) ^ ((Nat.clog 2 n : ℝ) * ↑(C + 1 : ℕ)) := by
        rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ ((ell : ℝ) * δ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (L : ℝ) ^ δ := by
        rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        simp only [L, Nat.cast_pow, Nat.cast_ofNat]

/-- Every word of the given length is the big-endian address of a table entry. -/
theorem targetAddress_surjective (ell : ℕ) : Function.Surjective (@targetAddress ell) := by
  intro w
  let ch : Fin ell → Bool := fun i => w i.rev
  let v := natOfChoices ell ch
  refine ⟨⟨v, natOfChoices_lt ell ch⟩, ?_⟩
  funext i
  calc
    targetAddress ⟨v, natOfChoices_lt ell ch⟩ i = choicesOfNat ell v i.rev := by
      simp only [targetAddress, choicesOfNat, Nat.testBit_eq_decide_div_mod_eq]
      rw [bitsOfLenLE_getElem _ _ _ i.rev.isLt]
      simp only [Fin.val_rev]
      simp only [show ell - (i.val + 1) = ell - 1 - i.val by omega]
    _ = ch i.rev := congrFun (choicesOfNat_natOfChoices ell ch) _
    _ = w i := by simp [ch]

end Sandwich
