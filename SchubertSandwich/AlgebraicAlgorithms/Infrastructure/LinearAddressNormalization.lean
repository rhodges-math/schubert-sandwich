import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Binary.AddressSlices
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.LinearTrimZero
import Complexitylib.Classes.P.Cobham.Internal.Reverse

/-! # Canonical little-endian output for packed address arithmetic -/

namespace RelativizedClasses

open Complexity

/-- Remove irrelevant high zeros from a binary register before emitting its address. -/
def canonicalAddressWord (bits : List Bool) : List Bool :=
  (bits.reverse.dropWhile Bool.not).reverse

private theorem dropWhile_not_value (bits : List Bool) :
    Nat.fromBits (bits.dropWhile Bool.not) = Nat.fromBits bits := by
  induction bits with
  | nil => rfl
  | cons bit later ih =>
    cases bit <;> simp [List.dropWhile, Nat.fromBits, ih]

private theorem dropWhile_not_shape (bits : List Bool) :
    bits.dropWhile Bool.not = [] ∨ ∃ rest, bits.dropWhile Bool.not = true :: rest := by
  induction bits with
  | nil => exact Or.inl rfl
  | cons bit bits ih =>
    cases bit with
    | false => simpa [List.dropWhile] using ih
    | true => exact Or.inr ⟨bits, rfl⟩

/-- A word ending at its highest one bit is already canonical. -/
theorem bits_of_nonemptyAddress (bits : List Bool) :
    (Nat.fromBitsLE (bits ++ [true])).bits = bits ++ [true] := by
  induction bits with
  | nil => rfl
  | cons bit rest ih =>
    have positive : 0 < Nat.fromBitsLE (rest ++ [true]) := by
      rw [addressValue_append]
      change 0 < Nat.fromBitsLE rest + 2 ^ rest.length * 1
      have h : 0 < (2 : ℕ) ^ rest.length := Nat.two_pow_pos _
      omega
    simp only [List.cons_append]
    rw [Nat.fromBitsLE_cons]
    have positional :
        (if bit then 1 else 0) + 2 * Nat.fromBitsLE (rest ++ [true]) =
          Nat.bit bit (Nat.fromBitsLE (rest ++ [true])) := by
      rw [Nat.bit_val]
      cases bit <;> simp [Nat.add_comm]
    rw [positional, Nat.bits_append_bit _ _ (fun hz => (Nat.ne_of_gt positive hz).elim), ih]

/-- Canonicalization emits the binary code of exactly the same natural address. -/
theorem canonicalAddressWord_eq (bits : List Bool) :
    canonicalAddressWord bits = (Nat.fromBitsLE bits).bits := by
  let normalized := canonicalAddressWord bits
  have same : Nat.fromBitsLE normalized = Nat.fromBitsLE bits := by
    simpa only [normalized, canonicalAddressWord, Nat.fromBitsLE, List.reverse_reverse] using
      dropWhile_not_value bits.reverse
  rw [← same]
  change normalized = _
  rcases dropWhile_not_shape bits.reverse with empty | ⟨rest, found⟩
  · simp only [normalized, canonicalAddressWord, empty, List.reverse_nil]
    rfl
  · simp only [normalized, canonicalAddressWord, found, List.reverse_cons]
    exact (bits_of_nonemptyAddress rest.reverse).symm

/-- A canonical binary address is empty or ends at the highest one bit. -/
theorem addressBits_shape (value : ℕ) :
    value.bits = [] ∨ ∃ low, value.bits = low ++ [true] := by
  have canonical : canonicalAddressWord value.bits = value.bits := by
    rw [canonicalAddressWord_eq, Nat.fromBitsLE_bits]
  rcases dropWhile_not_shape value.bits.reverse with empty | ⟨tail, first⟩
  · left
    rw [← canonical, canonicalAddressWord, empty, List.reverse_nil]
  · right
    refine ⟨tail.reverse, ?_⟩
    rw [← canonical, canonicalAddressWord, first, List.reverse_cons]

private theorem addressBits_drop_shape (value index : ℕ) :
    value.bits.drop index = [] ∨ ∃ low, value.bits.drop index = low ++ [true] := by
  by_cases whole : value.bits.length ≤ index
  · exact Or.inl (List.drop_eq_nil_of_le whole)
  rcases addressBits_shape value with empty | ⟨low, written⟩
  · simp [empty] at whole
  · have fits : index ≤ low.length := by
      rw [written, List.length_append, List.length_singleton] at whole
      omega
    right
    refine ⟨low.drop index, ?_⟩
    rw [written, List.drop_append_of_le_length fits]

/-- The last digit after a low cut tests whether the original address reaches that radix. -/
theorem addressBits_drop_last (value index : ℕ) :
    (value.bits.drop index).getLastD false = decide (2 ^ index ≤ value) := by
  have threshold : value.bits.length ≤ index ↔ value < 2 ^ index := by
    rw [Nat.size_eq_bits_len, Nat.size_le]
  by_cases fits : value.bits.length ≤ index
  · rw [List.drop_eq_nil_of_le fits]
    exact (decide_eq_false (by have h := threshold.mp fits; omega : ¬2 ^ index ≤ value)).symm
  · have large : 2 ^ index ≤ value := by
      have opposite := fun h => fits (threshold.mpr h)
      omega
    rcases addressBits_drop_shape value index with empty | ⟨low, written⟩
    · have count := congrArg List.length empty
      simp only [List.length_drop, List.length_nil] at count
      omega
    · rw [written, List.getLastD_concat, decide_eq_true large]

end RelativizedClasses
