import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Fraction.SumSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.PowerLayout

/-! # Count all initial segments of a finite passing-flag stream -/

namespace RelativizedClasses

open scoped BigOperators

/-- The number of true flags at addresses strictly below the given address. -/
def prefixFlagCount {n : ℕ} (flags : Fin n → Bool) (i : Fin n) : ℕ :=
  ∑ j : Fin n, if j.val < i.val ∧ flags j = true then 1 else 0

private def prefixCountValues {q : ℕ} (flags : Fin (2 ^ q) → Bool)
    (i : Fin (2 ^ q)) (j : ℕ) : ZMod (2 ^ (2 ^ q)) :=
  if h : j < i.val then if flags ⟨j, h.trans i.isLt⟩ then 1 else 0 else 0

/-- Each prefix gets a separate parallel sum. -/
abbrev prefixCountBank (q : ℕ) : LayerSchedule := (wordSumSchedule q).replicate (2 ^ q)

/-- Load one-bit addends from precisely the earlier flags. -/
def prefixCountRoute (q wire : ℕ) : AddressedGate :=
  let width := (wordSumSchedule q).width
  let W := (carryAdderSchedule q).width
  let i := wire / width
  let j := wire % width / W
  let bit := wire % width % W
  if j < i ∧ bit = 0 then .copy j else .constant false

/-- Each output block contains the word for its number of predecessors. -/
abbrev prefixCountSchedule (q : ℕ) : LayerSchedule :=
  (bitSource (2 ^ q)).routeInto (prefixCountBank q) (prefixCountRoute q)

private theorem prefixCountRoute_word {q : ℕ} (flags : Fin (2 ^ q) → Bool)
    (i j : Fin (2 ^ q)) (bit : Fin (carryAdderSchedule q).width) :
    (prefixCountRoute q (i.val * (wordSumSchedule q).width +
      (j.val * (carryAdderSchedule q).width + bit.val))).eval ((bitSource (2 ^ q)).contents
        flags 0) =
      wordSumInputs (prefixCountValues flags i)
        ⟨j.val * (carryAdderSchedule q).width + bit.val, block_address_lt j bit⟩ := by
  let slot : Fin (wordSumSchedule q).width :=
    ⟨j.val * (carryAdderSchedule q).width + bit.val, block_address_lt j bit⟩
  simp only [prefixCountRoute, show i.val * (wordSumSchedule q).width +
    (j.val * (carryAdderSchedule q).width + bit.val) = i.val * (wordSumSchedule q).width +
      slot.val from rfl,
    block_address_div i slot, block_address_mod i slot]
  have hd : slot.val / (carryAdderSchedule q).width = j.val := block_address_div j bit
  have hm : slot.val % (carryAdderSchedule q).width = bit.val := block_address_mod j bit
  rw [hd, hm, wordSumInputs_bit]
  by_cases hb : bit.val = 0
  · have hbit : bit.val < 2 ^ q := hb ▸ (Nat.two_pow_pos q)
    by_cases hj : j.val < i.val
    · rw [ite_eq_left ⟨hj, hb⟩, AddressedGate.eval, bitSource_contents, dite_eq_left hbit,
        prefixCountValues, dite_eq_left hj]
      cases flags j
      · simp [modularBit]
      · simp [hb, modularBit_one]
    · rw [ite_eq_right (fun h => hj h.1), AddressedGate.eval, dite_eq_left hbit,
        prefixCountValues, dite_eq_right hj]
      simp only [modularBit, ZMod.val_zero, Nat.zero_testBit]
  · rw [ite_eq_right (fun h => hb h.2), AddressedGate.eval]
    by_cases hbit : bit.val < 2 ^ q
    · rw [dite_eq_left hbit]
      unfold prefixCountValues
      split
      · cases flags j
        · simp [modularBit]
        · simp [hb, modularBit_one]
      · simp only [modularBit, ZMod.val_zero, Nat.zero_testBit]
    · rw [dite_eq_right hbit]

private theorem prefixCountRoute_packed {q : ℕ} (flags : Fin (2 ^ q) → Bool) :
    (fun w : Fin (prefixCountBank q).literalCount =>
      (prefixCountRoute q w.val).eval ((bitSource (2 ^ q)).contents flags 0)) =
       (wordSumSchedule q).packBlocks (fun i => wordSumInputs (prefixCountValues flags i)) := by
  funext wire
  obtain ⟨i, slot, hw⟩ := exists_block_address wire
  obtain ⟨j, bit, hs⟩ := exists_block_address (show Fin (2 ^ q * (carryAdderSchedule q).width)
    from slot)
  have hslot : slot = ⟨j.val * (carryAdderSchedule q).width + bit.val, block_address_lt j bit⟩ :=
    Fin.ext hs
  simp only [LayerSchedule.packBlocks, hw, block_address_div i slot, block_address_mod i slot,
    dite_eq_left slot.isLt]
  change (prefixCountRoute q (i.val * (wordSumSchedule q).width + slot.val)).eval _ =
    wordSumInputs (prefixCountValues flags i) slot
  rw [hslot]
  exact prefixCountRoute_word flags i j bit

/-- The low word of a block is the exact count of flags before that block. -/
theorem prefixCountSchedule_contents {q : ℕ} (flags : Fin (2 ^ q) → Bool)
    (i bit : Fin (2 ^ q)) :
    (prefixCountSchedule q).contents flags (prefixCountSchedule q).depth
      (i.val * (wordSumSchedule q).width + bit.val) =
      modularBit (prefixFlagCount flags i : ZMod (2 ^ (2 ^ q))) bit := by
  rw [LayerSchedule.routeInto_contents, prefixCountRoute_packed]
  let s := wordSumSchedule q
  let j : Fin s.width := ⟨bit.val, bit.isLt.trans_le s.resultCount_le⟩
  change (s.replicate (2 ^ q)).contents _ s.depth (i.val * s.width + j.val) = _
  rw [s.replicate_contents _ s.depth i j, ← s.eval_eq_contents _ bit, wordSumSchedule_eval,
    ← Fin.sum_univ_eq_sum_range]
  congr 1
  unfold prefixFlagCount
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.val < i.val <;> simp [prefixCountValues, h]

end RelativizedClasses
