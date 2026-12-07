import SchubertSandwich.Encodings.IntEncode
import SchubertSandwich.LinearProgramming.Words.Mul
import SchubertSandwich.LinearProgramming.Vectors.Blocks

/-! # Canonical binary outputs from fitting arithmetic words

Taking the significant prefix of a binary word removes its zero padding. A negative
signed result is clamped to zero, so fitting integer words give canonical natural outputs.
-/

open Complexity Encodings LinearProgramming

namespace Encodings

/-- An unsigned numeral padded to a larger unary width has polynomial-time integer words. -/
theorem binaryValue_wordFn {W : List Bool → ℕ} {B : List Bool → List Bool}
    (hW : UnaryFn W) (hB : B ∈ FP) (hlen : ∀ z, (B z).length ≤ W z) :
    WordFn W (fun z => (Nat.fromBitsLE (B z) : ℤ)) := by
  refine mem_FP_of_eq (fitTo_mem_FP hW hB) fun z => ?_
  rw [fitTo_unsigned_word _ _ (hlen z), LinearProgramming.binValLE_eq_fromBitsLE]

private theorem take_size_binValLE (bits : List Bool) :
    bits.take (Nat.size (binValLE bits)) = (binValLE bits).bits := by
  rw [← Nat.toBitsLE_size]
  have hvalue : binValLE bits < 2 ^ Nat.size (binValLE bits) := Nat.size_le.mp le_rfl
  apply (eq_toBitsLE_iff hvalue).mpr
  refine ⟨?_, ?_⟩
  · rw [List.length_take, min_eq_left (Nat.size_le.mpr (binValLE_lt bits))]
  · rw [binValLE_take, Nat.mod_eq_of_lt hvalue]

/-- Canonicalizing any polynomial-time binary numeral remains polynomial-time. -/
theorem binaryValue_bits_mem_FP {B : List Bool → List Bool} (hB : B ∈ FP) :
    (fun z => (binValLE (B z)).bits) ∈ FP :=
  mem_FP_of_eq (take_mem_FP hB (binSize_unary hB)) fun z => take_size_binValLE (B z)

private theorem binValLE_word_toNat {W : ℕ} {v : ℤ} (hfit : Fits W v) (hv : 0 ≤ v) :
    binValLE (word W v) = v.toNat := by
  have hs : msb (word W v) = false := by
    rw [msb_word hfit]
    exact decide_eq_false (not_lt.mpr hv)
  have hi := wordInt_word hfit
  simp only [wordInt, hs, Bool.false_eq_true, ite_false] at hi
  simpa only [Int.toNat_natCast] using congrArg Int.toNat hi

/-- A fitting polynomial-time integer family yields its nonnegative part in canonical binary. -/
theorem wordFn_toNat_bits_mem_FP {W : List Bool → ℕ} {v : List Bool → ℤ}
    (hv : WordFn W v) (hfit : ∀ z, Fits (W z) (v z)) :
    (fun z => (v z).toNat.bits) ∈ FP := by
  have hneg := FPPred.neg_of_wordFn hv hfit
  have hcode := FPPred.ite_mem_FP hneg (constFn_mem_FP []) hv
  refine mem_FP_of_eq (binaryValue_bits_mem_FP hcode) fun z => ?_
  apply congrArg Nat.bits
  by_cases h : v z < 0
  · rw [ite_eq_left h, Int.toNat_eq_zero.mpr h.le]
    rfl
  · rw [ite_eq_right h]
    exact binValLE_word_toNat (hfit z) (le_of_not_gt h)

end Encodings
