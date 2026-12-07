import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Binary.AddressSlices
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Carry.Layout
import SchubertSandwich.LinearProgramming.Words.Add

/-! # Bit slicing and shift assembly for the carry bank directory -/

namespace RelativizedClasses

open Complexity LinearProgramming

private theorem addressValue_zeroes (length : ℕ) :
    Nat.fromBitsLE (List.replicate length false) = 0 := by
  induction length with
  | zero => rfl
  | succ length ih => simp [List.replicate_succ, Nat.fromBitsLE_cons, ih]

/-- Extend a little-endian address by zero and keep the declared width. -/
def addressAtWidth (width : ℕ) (bits : List Bool) : List Bool :=
  (bits ++ List.replicate width false).take width

/-- The zero-extended shift implements the modular encoding at its declared width. -/
theorem addressAtWidth_eq (width : ℕ) (bits : List Bool) :
    addressAtWidth width bits = Nat.toBitsLE width (Nat.fromBitsLE bits) := by
  apply Nat.fromBitsLE_inj_of_length_eq
  · simp only [addressAtWidth, List.length_take, List.length_append, List.length_replicate,
      Nat.length_toBitsLE]
    exact min_eq_left (by omega)
  · rw [addressAtWidth, addressValue_take, addressValue_append, addressValue_zeroes,
      Nat.mul_zero, Nat.add_zero, Nat.fromBitsLE_toBitsLE_mod]

private theorem packed_wadd (width a b : ℕ) :
    wadd (Nat.toBitsLE width a) (Nat.toBitsLE width b) = Nat.toBitsLE width (a + b) := by
  rw [← word_natCast, ← word_natCast, wadd_word, ← Nat.cast_add, word_natCast]

end RelativizedClasses
