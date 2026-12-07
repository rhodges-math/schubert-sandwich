import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.BinaryAddressArithmetic
import SchubertSandwich.LinearProgramming.Words.Quotient

/-! # Subtraction, division and remainder of compact binary indices -/

namespace RelativizedClasses

open Complexity Encodings LinearProgramming

private theorem addressMagnitude_lt (w : List Bool) {bits : ℕ} (h : w.length ≤ bits) :
    Nat.fromBitsLE w < 2 ^ bits :=
  (Nat.fromBitsLE_lt_pow_length w).trans_le (Nat.pow_le_pow_right (by decide) h)

/-- Saturating subtraction of two binary words takes polynomial time in their word lengths. -/
theorem binaryAddressSub_mem_FP {left right : List Bool → List Bool}
    (hl : left ∈ FP) (hr : right ∈ FP) :
    (fun data => (Nat.fromBitsLE (left data) - Nat.fromBitsLE (right data)).bits) ∈ FP := by
  let W := fun data => (left data).length + (right data).length + 2
  have hW : UnaryFn W := ((UnaryFn.length hl).add (UnaryFn.length hr)).add (UnaryFn.const 2)
  have hb := (binaryValue_wordFn hW hl (fun _ => by dsimp [W]; omega)).sub
    (binaryValue_wordFn hW hr (fun _ => by dsimp [W]; omega))
  have hfit (data : List Bool) : Fits (W data)
      ((Nat.fromBitsLE (left data) : ℤ) - (Nat.fromBitsLE (right data) : ℤ)) := by
    let width := (left data).length + (right data).length
    have hl' : (Nat.fromBitsLE (left data) : ℤ) < 2 ^ width := by
      exact_mod_cast addressMagnitude_lt (left data) (bits := width) (by dsimp [width]; omega)
    have hr' : (Nat.fromBitsLE (right data) : ℤ) < 2 ^ width := by
      exact_mod_cast addressMagnitude_lt (right data) (bits := width) (by dsimp [width]; omega)
    have hp : (0 : ℤ) < 2 ^ width := by positivity
    have hl₀ : (0 : ℤ) ≤ Nat.fromBitsLE (left data) := by positivity
    have hr₀ : (0 : ℤ) ≤ Nat.fromBitsLE (right data) := by positivity
    unfold Fits W
    rw [show (left data).length + (right data).length + 2 - 1 = width + 1 from rfl,
      pow_succ, abs_lt]
    omega
  refine mem_FP_of_eq (wordFn_toNat_bits_mem_FP hb hfit) fun data => ?_
  exact congrArg Nat.bits (Int.toNat_sub _ _)

/-- Unsigned division uses the fixed-width quotient and returns the canonical binary numeral. -/
theorem binaryAddressDiv_mem_FP {left right : List Bool → List Bool}
    (hl : left ∈ FP) (hr : right ∈ FP) :
    (fun data => (Nat.fromBitsLE (left data) / Nat.fromBitsLE (right data)).bits) ∈ FP := by
  let W := fun data => (left data).length + (right data).length + 1
  have hW : UnaryFn W := ((UnaryFn.length hl).add (UnaryFn.length hr)).add (UnaryFn.const 1)
  have hleft (data : List Bool) : (left data).length ≤ W data := by dsimp [W]; omega
  have hright (data : List Bool) : (right data).length ≤ W data := by dsimp [W]; omega
  have hlW := binaryValue_wordFn hW hl hleft
  have hrW := binaryValue_wordFn hW hr hright
  have hdivide : (fun data =>
      udiv (word (W data) (Nat.fromBitsLE (left data) : ℤ))
        (word (W data) (Nat.fromBitsLE (right data) : ℤ))) ∈ FP :=
    udiv_mem_FP hlW hrW
  have hpositive : FPPred (fun data => 0 < Nat.fromBitsLE (right data)) :=
    (binaryAddressLt_fpPred (constFn_mem_FP []) hr).of_iff fun _ => Iff.rfl
  refine mem_FP_of_eq (FPPred.ite_mem_FP hpositive (binaryValue_bits_mem_FP hdivide)
    (constFn_mem_FP [])) fun data => ?_
  by_cases hd : 0 < Nat.fromBitsLE (right data)
  · have hnum := addressMagnitude_lt (left data) (hleft data)
    have hden := addressMagnitude_lt (right data) (hright data)
    simp only [ite_eq_left hd]
    rw [word_natCast, word_natCast, udiv_toBitsLE hnum hd hden, binValLE_toBitsLE,
      Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt hnum)]
  · have hzero : Nat.fromBitsLE (right data) = 0 := by omega
    simp [hzero]

/-- The compact remainder uses subtraction after multiplying the quotient by the divisor. -/
theorem binaryAddressMod_mem_FP {left right : List Bool → List Bool}
    (hl : left ∈ FP) (hr : right ∈ FP) :
    (fun data => (Nat.fromBitsLE (left data) % Nat.fromBitsLE (right data)).bits) ∈ FP := by
  have hq := binaryAddressDiv_mem_FP hl hr
  have hp := binaryAddressMul_mem_FP hq hr
  refine mem_FP_of_eq (binaryAddressSub_mem_FP hl hp) fun data => ?_
  simp only [Nat.fromBitsLE_bits]
  apply congrArg Nat.bits
  have h := Nat.div_add_mod (Nat.fromBitsLE (left data)) (Nat.fromBitsLE (right data))
  rw [Nat.mul_comm] at h
  omega

end RelativizedClasses
