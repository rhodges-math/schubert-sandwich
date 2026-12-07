import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.NatDivision
import SchubertSandwich.LinearProgramming.Vectors.Loop

/-! # Binary address arithmetic with a short unary exponent -/

namespace RelativizedClasses.DirectoryNat

open Complexity Encodings LinearProgramming

/-- A polynomial-time unary exponent of a binary base has polynomial-time binary digits. -/
theorem powUnary {f n : List Bool → ℕ} (hf : DirectoryNat f) (hn : UnaryFn n) :
    DirectoryNat (fun x => f x ^ n x) := by
  let W := fun x => (f x).size * (n x + 1) + 2
  have hW : UnaryFn W :=
    ((hf.size_unary.mul (hn.add (UnaryFn.const 1))).add (UnaryFn.const 2))
  have hVal : WordFn W (fun x => (f x : ℤ)) := by
    have h := binaryValue_wordFn hW hf (fun x => by
      rw [Nat.size_eq_bits_len]
      exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _))
    simpa only [Nat.fromBitsLE_bits] using h
  have hFits (x : List Bool) : Fits (W x) ((f x : ℤ) ^ n x) := by
    have hBase : f x < 2 ^ (f x).size := Nat.size_le.mp le_rfl
    have hPow : f x ^ n x ≤ 2 ^ ((f x).size * n x) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hBase.le _
    have hWidth : (f x).size * n x < W x - 1 := by
      dsimp [W]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    unfold Fits
    rw [abs_of_nonneg (pow_nonneg (Int.natCast_nonneg _) _)]
    exact_mod_cast hPow.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hWidth)
  refine mem_FP_of_eq (wordFn_toNat_bits_mem_FP (hVal.pow hn) hFits) fun x => ?_
  rw [← Nat.cast_pow, Int.toNat_natCast]

end RelativizedClasses.DirectoryNat
