import SchubertSandwich.RelativizedClasses.CountEncoding
import SchubertSandwich.Encodings.IntEncode

/-! # Dividing a binary count by a polynomial-time power of two -/

namespace RelativizedClasses

open Complexity

private theorem binaryCountCode_drop (value digits : ℕ) :
    (binaryCountCode value).drop digits = binaryCountCode (value / 2 ^ digits) := by
  change value.bits.drop digits = (value / 2 ^ digits).bits
  induction digits with
  | zero => simp only [List.drop_zero, pow_zero, Nat.div_one]
  | succ i ih =>
      rw [← List.drop_drop (i := 1) (j := i), ih, List.drop_one, ← Nat.div2_bits_eq_tail,
        Nat.div2_val, Nat.div_div_eq_div_mul, pow_succ]

/-- Read the binary answer after dropping a unary input-dependent number of low bits. -/
def shiftCountAnswer (digits : List Bool → ℕ) (wire : List Bool) : List Bool :=
  (pairSnd wire).drop (digits (pairFst wire))

/-- Reading and shifting a framed count is polynomial time when the shift is unary effective. -/
theorem shiftCountAnswer_mem_FP {digits : List Bool → ℕ} (h : UnaryFn digits) :
    shiftCountAnswer digits ∈ FP :=
  drop_mem_FP pairSnd_mem_FP (h.comp pairFst_mem_FP)

/-- Shifting a canonical binary answer gives the quotient by the prescribed power of two. -/
theorem shiftCountAnswer_pair (digits : List Bool → ℕ) (input : List Bool) (answer : ℕ) :
    shiftCountAnswer digits (pair input (binaryCountCode answer)) =
      binaryCountCode (answer / 2 ^ digits input) := by
  rw [shiftCountAnswer, pairFst_pair, pairSnd_pair, binaryCountCode_drop]

end RelativizedClasses
