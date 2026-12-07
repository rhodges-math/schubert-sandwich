import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ConvolutionSeparated
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.EncodedProduct
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.PowerLayout

/-! # Truncated polynomial powers by a fixed padded product bank -/

namespace RelativizedClasses

open Polynomial
open scoped Polynomial

/-- Allocate one convolution block per factor in the padded exponent bank. -/
abbrev polynomialPowerBank (q t : ℕ) : LayerSchedule :=
  encodedProductBank (2 ^ q * 2 ^ q) t (convolutionSeparated q) rfl

/-- Each factor is either the input polynomial or the padded identity. -/
def polynomialPowerRoute (q exponent wire : ℕ) : AddressedGate :=
  let j := wire / (convolutionSeparated q).width
  let k := wire % (convolutionSeparated q).width
  if k < 2 ^ q * 2 ^ q then
    if j < exponent then .copy k else .constant (decide (k = 0))
  else .constant false

/-- The zero polynomial has an all-zero coefficient array. -/
theorem polynomialPrefixBits_zero {q : ℕ} (i : Fin (2 ^ q * 2 ^ q)) :
    polynomialPrefixBits (0 : (ZMod (2 ^ (2 ^ q)))[X]) i = false := by
  simp only [polynomialPrefixBits, coeff_zero, modularBit, ZMod.val_zero, Nat.zero_testBit]

/-- The identity has just the first bit set. -/
theorem polynomialPrefixBits_one {q : ℕ} (i : Fin (2 ^ q * 2 ^ q)) :
    polynomialPrefixBits (1 : (ZMod (2 ^ (2 ^ q)))[X]) i = decide (i.val = 0) := by
  obtain ⟨j, k, he⟩ := exists_block_address i
  have hi : i = polynomialPrefixAddress j k := Fin.ext he
  rw [hi, polynomialPrefixBits_at, coeff_one]
  by_cases hj : j.val = 0
  · rw [ite_eq_left hj, modularBit_one]
    simp only [polynomialPrefixAddress, hj, zero_mul, zero_add]
  · rw [ite_eq_right hj]
    have hn : (polynomialPrefixAddress j k).val ≠ 0 :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.zero_lt_of_ne_zero hj) (Nat.two_pow_pos _))
        (Nat.le_add_right _ _))
    simp only [modularBit, ZMod.val_zero, Nat.zero_testBit, hn, decide_false]

/-- Padding a repeated factor with identities preserves the requested power. -/
theorem paddedPowerProduct {M : Type*} [Monoid M] (p : M) (n exponent : ℕ) :
    ((List.range n).map (fun j => if j < exponent then p else 1)).prod = p ^ min exponent n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih]
    by_cases h : n < exponent
    · simp only [List.map_singleton, List.prod_cons, List.prod_nil, ite_eq_left h, mul_one,
        min_eq_right h.le, min_eq_right (Nat.succ_le_of_lt h), pow_succ]
    · simp only [List.map_singleton, List.prod_cons, List.prod_nil, ite_eq_right h, mul_one,
        min_eq_left (Nat.le_of_not_gt h),
        min_eq_left ((Nat.le_of_not_gt h).trans (Nat.le_succ n))]

private theorem polynomialPowerRoute_packed {q t : ℕ} (p : (ZMod (2 ^ (2 ^ q)))[X])
    (exponent : ℕ) :
    (fun w : Fin (polynomialPowerBank q t).literalCount =>
      (polynomialPowerRoute q exponent w.val).eval
        ((bitSource _).contents (polynomialPrefixBits p) 0)) =
      encodedProductInputs (t := t) (convolutionSeparated q) rfl polynomialPrefixBits
        (fun j => if j < exponent then p else 1) 0 := by
  funext wire
  obtain ⟨j, k, hw⟩ := exists_block_address wire
  simp only [polynomialPowerRoute, encodedProductInputs, LayerSchedule.packBlocks, hw,
    block_address_div j k, block_address_mod j k]
  by_cases hk : k.val < 2 ^ q * 2 ^ q
  · have hl : k.val < (convolutionSeparated q).literalCount := by change k.val < 2 * _; omega
    simp only [ite_eq_left hk, dite_eq_left hl, binaryBitInputs, carryInputs, Fin.val_cast,
      dite_eq_left hk]
    by_cases hj : j.val < exponent
    · simp only [ite_eq_left hj, AddressedGate.eval]
      exact bitSource_contents (polynomialPrefixBits p) ⟨k.val, hk⟩
    · simp only [ite_eq_right hj, AddressedGate.eval]
      exact (polynomialPrefixBits_one ⟨k.val, hk⟩).symm
  · rw [ite_eq_right hk, AddressedGate.eval]
    by_cases hl : k.val < (convolutionSeparated q).literalCount
    · simp only [dite_eq_left hl, binaryBitInputs, carryInputs, Fin.val_cast, dite_eq_right hk,
        polynomialPrefixBits_zero]
    · rw [dite_eq_right hl]

end RelativizedClasses
