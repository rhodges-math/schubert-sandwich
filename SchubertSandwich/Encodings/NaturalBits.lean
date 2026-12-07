import SchubertSandwich.Encodings.IntEncode
import Mathlib.Data.Nat.Log

/-!
# Polynomial-time natural bit lengths and binary ceiling logarithms

Unary size parameters have polynomial-time significant binary lengths. The ceiling base-two
logarithm is the significant length of the predecessor, including the zero and one cases.
-/

namespace Encodings

open Complexity LinearProgramming

/-- Computing the significant bit length of a unary parameter is polynomial-time. -/
theorem natSize_unary {N : List Bool → ℕ} (hN : UnaryFn N) :
    UnaryFn fun z => Nat.size (N z) := by
  have hs := binSize_unary (WordFn.ofNat (hN.add (UnaryFn.const 1)) hN)
  apply hs.of_eq
  intro z
  dsimp only
  apply congrArg Nat.size
  rw [binValLE_word, residue_natCast, Nat.mod_eq_of_lt]
  exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- The binary ceiling logarithm is the significant bit length of the predecessor. -/
theorem clog_two_eq_size_pred (n : ℕ) : Nat.clog 2 n = Nat.size (n - 1) := by
  apply le_antisymm
  · apply (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).2
    have hs : n - 1 < 2 ^ Nat.size (n - 1) := Nat.size_le.mp le_rfl
    omega
  · apply Nat.size_le.mpr
    have hc := Nat.le_pow_clog (by norm_num : 1 < 2) n
    have hp : 1 ≤ 2 ^ Nat.clog 2 n := Nat.one_le_two_pow
    omega

/-- Computing a binary ceiling logarithm of a unary parameter is polynomial-time. -/
theorem natClogTwo_unary {N : List Bool → ℕ} (hN : UnaryFn N) :
    UnaryFn fun z => Nat.clog 2 (N z) :=
  (natSize_unary (hN.sub (UnaryFn.const 1))).of_eq fun z => (clog_two_eq_size_pred (N z)).symm

end Encodings
