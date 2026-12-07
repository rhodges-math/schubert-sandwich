import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.ProductBank
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Product.Arms

/-! # A circuit for products in the denominator-clearing table -/

namespace RelativizedClasses

open scoped BigOperators

/-- Each fraction occupies one numerator and one denominator word. -/
abbrev fractionRowSource (q t : ℕ) : LayerSchedule := bitSource (2 ^ t * (2 * 2 ^ q))

/-- Use one product row per substituted numerator and an intact denominator row. -/
abbrev fractionRowProducts (q t : ℕ) : LayerSchedule :=
  (wordProductBank q t).replicate (2 ^ t + 1)

/-- Pack the signed integer numerator and unsigned denominator residues. -/
def fractionRowInputs {q t : ℕ} (a b : Fin (2 ^ t) → ZMod (2 ^ (2 ^ q)))
    (i : Fin (fractionRowSource q t).literalCount) : Bool :=
  let w := 2 ^ q
  have hw : 0 < 2 * w := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  let j : Fin (2 ^ t) := ⟨i.val / (2 * w), (Nat.div_lt_iff_lt_mul hw).mpr i.isLt⟩
  carryInputs (modularBit (a j)) (modularBit (b j)) ⟨i.val % (2 * w), Nat.mod_lt _ hw⟩

/-- Substitute the numerator only on the designated diagonal of the product bank. -/
def fractionRowRoute (q t wire : ℕ) : AddressedGate :=
  let row := wire / (wordProductBank q t).width
  let arm := wire % (wordProductBank q t).width
  let j := arm / (productSchedule q).width
  let k := arm % (productSchedule q).width
  if k < 2 ^ q then
    .copy (j * (2 * 2 ^ q) + (if row = j then k else 2 ^ q + k))
  else .constant false

/-- Run the product rows simultaneously. -/
abbrev fractionRowSchedule (q t : ℕ) : LayerSchedule :=
  (fractionRowSource q t).routeInto (fractionRowProducts q t) (fractionRowRoute q t)

/-- The pair of coefficient words is stored at its packed literal address. -/
theorem fractionRowSource_read {q t : ℕ} (a b : Fin (2 ^ t) → ZMod (2 ^ (2 ^ q)))
    (j : Fin (2 ^ t)) (k : Fin (2 * 2 ^ q)) :
    (fractionRowSource q t).contents (fractionRowInputs a b) 0
      (j.val * (2 * 2 ^ q) + k.val) = carryInputs (modularBit (a j)) (modularBit (b j)) k := by
  let i : Fin (fractionRowSource q t).literalCount :=
    ⟨j.val * (2 * 2 ^ q) + k.val, block_address_lt j k⟩
  change (bitSource _).contents (fractionRowInputs a b) 0 i.val = _
  rw [bitSource_contents]
  simp only [fractionRowInputs, i, block_address_div, block_address_mod]

private theorem wordProductBankInputs_lookup {q t : ℕ} (values : ℕ → ZMod (2 ^ (2 ^ q)))
    (j : Fin (2 ^ t)) (k : Fin (productSchedule q).width) :
    wordProductBankInputs values ⟨j.val * (productSchedule q).width + k.val, block_address_lt j k⟩ =
      if h : k.val < 2 ^ q then modularBit (values j.val) ⟨k.val, h⟩ else false := by
  simp only [wordProductBankInputs, LayerSchedule.packBlocks, block_address_div j k,
    block_address_mod j k]
  by_cases h : k.val < 2 ^ q
  · have hl : k.val < (productSchedule q).literalCount := by change k.val < 2 * 2 ^ q; omega
    rw [dite_eq_left hl, dite_eq_left h]
    simp only [binaryWordInputs, carryInputs, Fin.val_cast, dite_eq_left h]
  · rw [dite_eq_right h]
    by_cases hl : k.val < (productSchedule q).literalCount
    · rw [dite_eq_left hl]
      simp only [binaryWordInputs, carryInputs, Fin.val_cast, dite_eq_right h, modularBit,
        ZMod.val_zero, Nat.zero_testBit]
    · rw [dite_eq_right hl]

private def fractionRowValues {q t : ℕ} (a b : Fin (2 ^ t) → ZMod (2 ^ (2 ^ q)))
    (row : Fin (2 ^ t + 1)) (j : ℕ) : ZMod (2 ^ (2 ^ q)) :=
  if h : j < 2 ^ t then
    if row.val = j then a ⟨j, h⟩ else b ⟨j, h⟩
  else 1

private theorem fractionRowRoute_packed {q t : ℕ}
    (a b : Fin (2 ^ t) → ZMod (2 ^ (2 ^ q))) :
    (fun w : Fin (fractionRowProducts q t).literalCount =>
      (fractionRowRoute q t w.val).eval ((fractionRowSource q t).contents (fractionRowInputs
        a b) 0)) =
      (wordProductBank q t).packBlocks (fun r => wordProductBankInputs (fractionRowValues a
        b r)) := by
  funext wire
  obtain ⟨row, arm, he⟩ := exists_block_address wire
  obtain ⟨j, bit, hj⟩ := exists_block_address (show Fin (2 ^ t * (productSchedule q).width)
    from arm)
  have hL : arm.val < (wordProductBank q t).literalCount := arm.isLt
  have ha : arm = ⟨j.val * (productSchedule q).width + bit.val, block_address_lt j bit⟩ :=
    Fin.ext hj
  simp only [fractionRowRoute, LayerSchedule.packBlocks, he, block_address_div row arm,
    block_address_mod row arm, dite_eq_left hL]
  have hr : (⟨row.val, row.isLt⟩ : Fin (2 ^ t + 1)) = row := rfl
  rw [hr]
  change (if arm.val % (productSchedule q).width < 2 ^ q then
    AddressedGate.copy ((arm.val / (productSchedule q).width) * (2 * 2 ^ q) +
      (if row.val = arm.val / (productSchedule q).width then arm.val % (productSchedule q).width
        else 2 ^ q + arm.val % (productSchedule q).width))
    else .constant false).eval _ = wordProductBankInputs (t := t) (fractionRowValues a b row) arm
  rw [ha, wordProductBankInputs_lookup, block_address_div j bit, block_address_mod j bit]
  by_cases h : bit.val < 2 ^ q
  · rw [ite_eq_left h, dite_eq_left h, AddressedGate.eval]
    by_cases hrow : row.val = j.val
    · rw [ite_eq_left hrow]
      let k : Fin (2 * 2 ^ q) := ⟨bit.val, by omega⟩
      change (fractionRowSource q t).contents (fractionRowInputs a b) 0
        (j.val * (2 * 2 ^ q) + k.val) = _
      rw [fractionRowSource_read]
      simp only [fractionRowValues, dite_eq_left j.isLt, ite_eq_left hrow, carryInputs, k,
        dite_eq_left h]
    · rw [ite_eq_right hrow]
      let k : Fin (2 * 2 ^ q) := ⟨2 ^ q + bit.val, by omega⟩
      change (fractionRowSource q t).contents (fractionRowInputs a b) 0
        (j.val * (2 * 2 ^ q) + k.val) = _
      rw [fractionRowSource_read]
      have hk : ¬ k.val < 2 ^ q := by dsimp only [k]; omega
      simp only [fractionRowValues, dite_eq_left j.isLt, ite_eq_right hrow, carryInputs,
        dite_eq_right hk, k, Nat.add_sub_cancel_left]
  · rw [ite_eq_right h, dite_eq_right h]
    rfl

/-- Each output row is precisely the corresponding product of modular words. -/
theorem fractionRowSchedule_contents {q t : ℕ} (a b : Fin (2 ^ t) → ZMod (2 ^ (2 ^ q)))
    (row : Fin (2 ^ t + 1)) (i : Fin (2 ^ q)) :
    (fractionRowSchedule q t).contents (fractionRowInputs a b) (fractionRowSchedule q t).depth
      (row.val * (wordProductBank q t).width + i.val) =
        modularBit (∏ j : Fin (2 ^ t), if row.val = j.val then a j else b j) i := by
  rw [LayerSchedule.routeInto_contents, fractionRowRoute_packed]
  let P := wordProductBank q t
  let args := fun r => wordProductBankInputs (t := t) (fractionRowValues a b r)
  let j : Fin P.width := ⟨i.val, i.isLt.trans_le P.resultCount_le⟩
  change (P.replicate (2 ^ t + 1)).contents (P.packBlocks args) P.depth (row.val * P.width
    + j.val) = _
  rw [P.replicate_contents args P.depth row j]
  rw [← P.eval_eq_contents (args row) i, wordProductBank_eval, ← Fin.prod_univ_eq_prod_range]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  exact dite_eq_left j.isLt

end RelativizedClasses
