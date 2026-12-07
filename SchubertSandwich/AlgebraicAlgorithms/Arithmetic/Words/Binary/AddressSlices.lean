import SchubertSandwich.Encodings.NaturalBits
import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.BinaryAddressArithmetic

/-! # Packed bit cuts for power-of-two gate layouts -/

namespace RelativizedClasses

open Complexity

/-- Appending high bits to a little-endian word multiplies their value by the low radix. -/
theorem addressValue_append (lo hi : List Bool) :
    Nat.fromBitsLE (lo ++ hi) =
      Nat.fromBitsLE lo + 2 ^ lo.length * Nat.fromBitsLE hi := by
  induction lo with
  | nil => simp only [List.nil_append, List.length_nil, show Nat.fromBitsLE [] = 0 by rfl,
    pow_zero, one_mul,
      zero_add]
  | cons b lo ih =>
    simp only [List.cons_append, List.length_cons, Nat.fromBitsLE_cons, ih, pow_succ]
    ring

/-- Cutting off the high part of a little-endian address computes the remainder. -/
theorem addressValue_take (bits : List Bool) (count : ℕ) :
    Nat.fromBitsLE (bits.take count) = Nat.fromBitsLE bits % 2 ^ count := by
  by_cases h : count ≤ bits.length
  · have split := addressValue_append (bits.take count) (bits.drop count)
    have width : (bits.take count).length = count := by rw [List.length_take, min_eq_left h]
    have small : Nat.fromBitsLE (bits.take count) < 2 ^ count := by
      simpa only [width] using Nat.fromBitsLE_lt_pow_length (bits.take count)
    rw [List.take_append_drop, width] at split
    rw [split, Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt small]
  · have short : bits.length ≤ count := by omega
    rw [List.take_of_length_le short, Nat.mod_eq_of_lt]
    exact (Nat.fromBitsLE_lt_pow_length _).trans_le (Nat.pow_le_pow_right (by decide) short)

private theorem take_drop_address (bits : List Bool) (lo mid : ℕ) :
    (bits.take (lo + mid)).drop lo = (bits.drop lo).take mid := by
  induction lo generalizing bits with
  | zero => simp
  | succ lo ih =>
    cases bits with
    | nil => simp
    | cons b bs =>
      rw [show lo.succ + mid = (lo + mid).succ from by omega]
      simpa only [List.take_succ_cons, List.drop_succ_cons] using ih bs

/-- The three cuts that address a packed array of power-of-two rows and columns. -/
structure PackedAddressCuts where
  /-- Digits below the column boundary. -/
  column : List Bool
  /-- Digits between the column and bank boundaries. -/
  row : List Bool
  /-- Digits on or above the bank boundary. -/
  bank : List Bool

end RelativizedClasses
