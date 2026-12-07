import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelBlocks
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.AdderCorrect
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ModularWordBits

/-! # One layer of disjoint shifted partial products -/

namespace RelativizedClasses

/-- Each multiplier bit contributes one shifted copy gated by that bit. -/
def shiftedMultiplicand {n : ℕ} (x y : ZMod (2 ^ n)) (j : Fin n) : ZMod (2 ^ n) :=
  if modularBit y j then x * 2 ^ j.val else 0

private theorem two_words_le_productWidth (q : ℕ) :
    2 * 2 ^ q ≤ 2 ^ q * (carryAdderSchedule q).width := by
  have h := (carryAdderSchedule q).literalCount_le
  change 2 * 2 ^ q ≤ (carryAdderSchedule q).width at h
  exact h.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))

/-- Initialize a block for each source multiplier bit, reserving carry workspace
inside every block. -/
abbrev productSeedSchedule (q : ℕ) : LayerSchedule where
  width := 2 ^ q * (carryAdderSchedule q).width
  depth := 1
  literalCount := 2 * 2 ^ q
  resultCount := 2 ^ q * (carryAdderSchedule q).width
  literalCount_le := two_words_le_productWidth q
  resultCount_le := le_rfl
  gate _ wire :=
    let block := wire / (carryAdderSchedule q).width
    let i := wire % (carryAdderSchedule q).width
    if i < 2 ^ q ∧ block ≤ i then .conj (i - block) (2 ^ q + block) else .constant false

/-- The output of the initial layer is exactly the modular word for the block's
shifted partial product. -/
theorem productSeedSchedule_bit {q : ℕ} (x y : ZMod (2 ^ (2 ^ q)))
    (b i : Fin (2 ^ q)) :
    (productSeedSchedule q).contents (carryInputs (modularBit x) (modularBit y)) 1
      (b.val * (carryAdderSchedule q).width + i.val) = modularBit (shiftedMultiplicand x y
        b) i := by
  let A := carryAdderSchedule q
  let n := 2 ^ q
  have hA : 2 * n ≤ A.width := A.literalCount_le
  have hi : i.val < A.width := i.isLt.trans_le ((Nat.le_mul_of_pos_left _ (by decide : 0 <
    2)).trans hA)
  let j : Fin A.width := ⟨i.val, hi⟩
  have hb := block_address_lt b j
  have hd := block_address_div b j
  have hm := block_address_mod b j
  let input := carryInputs (modularBit x) (modularBit y)
  change (productSeedSchedule q).contents input 1 (b.val * A.width + j.val) = _
  rw [LayerSchedule.contents, ite_eq_left (show (0 : ℕ) < 1 ∧ _ from ⟨by decide, hb⟩)]
  have hgate : (productSeedSchedule q).gate 0 (b.val * A.width + j.val) =
      if j.val < n ∧ b.val ≤ j.val then .conj (j.val - b.val) (n + b.val) else .constant false := by
    simp only [hd, hm, A, n]
  rw [hgate]
  change (if j.val < n ∧ b.val ≤ j.val then
      AddressedGate.conj (j.val - b.val) (n + b.val) else .constant false).eval
      ((productSeedSchedule q).contents input 0) = _
  rw [shiftedMultiplicand, modularBit_shift_ite]
  by_cases h : b.val ≤ i.val
  · rw [ite_eq_left ⟨i.isLt, h⟩, AddressedGate.eval]
    have hleft : i.val - b.val < n := by have := i.isLt; omega
    let k : Fin n := ⟨i.val - b.val, hleft⟩
    have hl : (productSeedSchedule q).contents input 0 k.val = modularBit x k :=
      carryInputs_initial_left (modularBit x) (modularBit y) k
    have hr : (productSeedSchedule q).contents input 0 (n + b.val) = modularBit y b :=
      carryInputs_initial_right (modularBit x) (modularBit y) b
    change ((productSeedSchedule q).contents input 0 k.val &&
      (productSeedSchedule q).contents input 0 (n + b.val)) = _
    rw [hl, hr]
    simp [modularBit, h, k]
  · simp [j, h, AddressedGate.eval]

end RelativizedClasses
