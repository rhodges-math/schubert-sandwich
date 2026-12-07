import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ConvolutionSchedule

/-! # Two contiguous polynomial operands for the convolution schedule -/

namespace RelativizedClasses

open Polynomial
open scoped Polynomial

/-- The bits of the coefficient prefix, in increasing degree order. -/
def polynomialPrefixBits {q : ℕ} (p : (ZMod (2 ^ (2 ^ q)))[X])
    (i : Fin (2 ^ q * 2 ^ q)) : Bool :=
  modularBit (p.coeff (i.val / (2 ^ q)))
    ⟨i.val % (2 ^ q), Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- The output address of a chosen bit of a chosen coefficient. -/
def polynomialPrefixAddress {q : ℕ} (i j : Fin (2 ^ q)) : Fin (2 ^ q * 2 ^ q) :=
  ⟨i.val * 2 ^ q + j.val, block_address_lt i j⟩

/-- Lookup at an output address returns the corresponding modular bit. -/
theorem polynomialPrefixBits_at {q : ℕ} (p : (ZMod (2 ^ (2 ^ q)))[X])
    (i j : Fin (2 ^ q)) :
    polynomialPrefixBits p (polynomialPrefixAddress i j) = modularBit (p.coeff i.val) j := by
  simp only [polynomialPrefixBits, polynomialPrefixAddress, block_address_div, block_address_mod]

/-- Two complete prefixes are stored consecutively before the interleave layer. -/
abbrev convolutionSeparatedSource (q : ℕ) : LayerSchedule := bitSource (2 * (2 ^ q * 2 ^ q))

/-- Interleave the first and second operands by coefficient. -/
def convolutionSeparatedRoute (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let i := wire / (2 * n)
  let j := wire % (2 * n)
  .copy (if j < n then i * n + j else n * n + (i * n + (j - n)))

/-- Truncated convolution with a conventional pair of fixed operand prefixes. -/
abbrev convolutionSeparated (q : ℕ) : LayerSchedule :=
  (convolutionSeparatedSource q).routeInto (convolutionSchedule q) (convolutionSeparatedRoute q)

private theorem convolutionSeparatedRoute_packed {q : ℕ} (p r : (ZMod (2 ^ (2 ^ q)))[X]) :
    (fun w : Fin (convolutionSchedule q).literalCount =>
      (convolutionSeparatedRoute q w.val).eval ((convolutionSeparatedSource q).contents
        (carryInputs (polynomialPrefixBits p) (polynomialPrefixBits r)) 0)) =
      convolutionInputs p r := by
  funext w
  obtain ⟨i, j, hw⟩ := exists_block_address (show Fin (2 ^ q * (2 * 2 ^ q)) from w)
  have hp : w.val = i.val * (2 * 2 ^ q) + j.val := hw
  simp only [convolutionSeparatedRoute, convolutionInputs, hp, block_address_div i j,
    block_address_mod i j, AddressedGate.eval]
  by_cases h : j.val < 2 ^ q
  · rw [ite_eq_left h, carryInputs, dite_eq_left h]
    let k : Fin (2 ^ q) := ⟨j.val, h⟩
    let pos := polynomialPrefixAddress i k
    have hpos : pos.val < 2 * (2 ^ q * 2 ^ q) := by have hh := pos.isLt; omega
    change (convolutionSeparatedSource q).contents
      (carryInputs (polynomialPrefixBits p) (polynomialPrefixBits r)) 0 pos.val = _
    simp only [LayerSchedule.contents, dite_eq_left hpos, carryInputs, dite_eq_left pos.isLt]
    exact polynomialPrefixBits_at p i k
  · rw [ite_eq_right h, carryInputs, dite_eq_right h]
    let k : Fin (2 ^ q) := ⟨j.val - 2 ^ q, by have hh := j.isLt; omega⟩
    let pos := polynomialPrefixAddress i k
    let n := 2 ^ q * 2 ^ q
    have hpos : n + pos.val < 2 * n := by have hh := pos.isLt; omega
    have hh : ¬ n + pos.val < n := by omega
    change (convolutionSeparatedSource q).contents
      (carryInputs (polynomialPrefixBits p) (polynomialPrefixBits r)) 0 (n + pos.val) = _
    have hd : n + pos.val - 2 ^ q * 2 ^ q = pos.val := Nat.add_sub_cancel_left n pos.val
    simp only [LayerSchedule.contents, dite_eq_left (show n + pos.val < (convolutionSeparatedSource
      q).literalCount from hpos),
      carryInputs, dite_eq_right (show ¬ n + pos.val < 2 ^ q * 2 ^ q from hh), hd]
    exact polynomialPrefixBits_at r i k

/-- The output prefix encodes the first coefficients of the polynomial product. -/
theorem convolutionSeparated_eval {q : ℕ} (p r : (ZMod (2 ^ (2 ^ q)))[X])
    (i : Fin (2 ^ q * 2 ^ q)) :
    (convolutionSeparated q).circuit.eval (carryInputs (polynomialPrefixBits p)
      (polynomialPrefixBits r)) i = polynomialPrefixBits (p * r) i := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change (convolutionSchedule q).contents
    (fun w => (convolutionSeparatedRoute q w.val).eval ((convolutionSeparatedSource q).contents
      (carryInputs (polynomialPrefixBits p) (polynomialPrefixBits r)) 0))
    (convolutionSchedule q).depth i.val = _
  rw [convolutionSeparatedRoute_packed, ← LayerSchedule.eval_eq_contents]
  obtain ⟨j, k, hjk⟩ := exists_block_address i
  have he : i = polynomialPrefixAddress j k := Fin.ext hjk
  rw [he, polynomialPrefixBits_at]
  exact convolutionSchedule_eval p r j k

/-- Interleaving adds one layer to the convolution. -/
theorem convolutionSeparated_depth (q : ℕ) :
    (convolutionSeparated q).depth = 6 + 2 * (q * (2 * q + 9)) := by
  change 0 + (1 + (convolutionSchedule q).depth) = _
  rw [convolutionSchedule_depth]
  omega

/-- The interleaved frame fits the checked convolution width bound. -/
theorem convolutionSeparated_width_le (q : ℕ) :
    (convolutionSeparated q).width ≤ 2 ^ (6 * q + 4) := by
  change max (2 * (2 ^ q * 2 ^ q)) (convolutionSchedule q).width ≤ _
  apply max_le _ (convolutionSchedule_width_le q)
  change 2 ^ 1 * (2 ^ q * 2 ^ q) ≤ _
  simp only [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end RelativizedClasses
