import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.LayerSchedule

/-! # Disjoint parallel copies of an instruction schedule -/

namespace RelativizedClasses

/-- Move the typed operands of a gate into a register block beginning at an offset. -/
def ParallelBitGate.atOffset {width : ℕ} (offset : ℕ) : ParallelBitGate width → AddressedGate
  | .constant b => .constant b
  | .copy i => .copy (offset + i.val)
  | .neg i => .neg (offset + i.val)
  | .conj i j => .conj (offset + i.val) (offset + j.val)
  | .disj i j => .disj (offset + i.val) (offset + j.val)

/-- A shifted gate evaluates on the corresponding part of the register array. -/
theorem ParallelBitGate.eval_atOffset {width : ℕ} (offset : ℕ) (read : ℕ → Bool)
    (gate : ParallelBitGate width) :
    (gate.atOffset offset).eval read = gate.eval (fun j => read (offset + j.val)) := by
  cases gate <;> rfl

/-- A wire in a block has an address inside the combined register array. -/
theorem block_address_lt {blocks width : ℕ} (block : Fin blocks) (i : Fin width) :
    block.val * width + i.val < blocks * width := by
  calc
    block.val * width + i.val < (block.val + 1) * width := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left i.isLt _
    _ ≤ blocks * width := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt block.isLt)

/-- Division recovers the block of a valid block address. -/
theorem block_address_div {blocks width : ℕ} (block : Fin blocks) (i : Fin width) :
    (block.val * width + i.val) / width = block.val := by
  have hw : 0 < width := Nat.zero_lt_of_lt i.isLt
  rw [Nat.mul_comm block.val, Nat.mul_add_div hw, Nat.div_eq_of_lt i.isLt, Nat.add_zero]

/-- The remainder recovers the local wire of a valid block address. -/
theorem block_address_mod {blocks width : ℕ} (block : Fin blocks) (i : Fin width) :
    (block.val * width + i.val) % width = i.val := by
  rw [Nat.mul_comm block.val, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]

/-- Execute the same bounded-width schedule simultaneously on disjoint register blocks. -/
abbrev LayerSchedule.replicate (s : LayerSchedule) (blocks : ℕ) : LayerSchedule where
  width := blocks * s.width
  depth := s.depth
  literalCount := blocks * s.width
  resultCount := blocks * s.width
  literalCount_le := le_rfl
  resultCount_le := le_rfl
  gate step i := ((s.gate step (i % s.width)).restrict s.width).atOffset (i / s.width * s.width)

/-- Place each block's literal prefix in its own register block, with zero padding. -/
def LayerSchedule.packBlocks (s : LayerSchedule) {blocks : ℕ}
    (inputs : Fin blocks → Fin s.literalCount → Bool) (i : Fin (blocks * s.width)) : Bool :=
  if h : i.val % s.width < s.literalCount then
    inputs ⟨i.val / s.width, by
      have hw : 0 < s.width := by
        by_contra! hz
        have he : s.width = 0 := by omega
        have hbound : blocks * s.width ≤ 0 := by rw [he, Nat.mul_zero]
        exact Nat.not_lt_zero _ (i.isLt.trans_le hbound)
      exact (Nat.div_lt_iff_lt_mul hw).2 i.isLt⟩ ⟨i.val % s.width, h⟩
  else false

private theorem block_packed_bit (s : LayerSchedule) {blocks : ℕ}
    (inputs : Fin blocks → Fin s.literalCount → Bool) (b : Fin blocks) (j : Fin s.width) :
    s.packBlocks inputs ⟨b.val * s.width + j.val, block_address_lt b j⟩ =
      s.contents (inputs b) 0 j.val := by
  simp only [LayerSchedule.packBlocks, block_address_div, block_address_mod, LayerSchedule.contents]

/-- A wire outside the register array always reads zero. -/
theorem contents_zero_outside (s : LayerSchedule) (input : Fin s.literalCount → Bool)
    (step wire : ℕ) (hw : ¬ wire < s.width) : s.contents input step wire = false := by
  cases step with
  | zero => simp [LayerSchedule.contents, show ¬ wire < s.literalCount from
      fun hw' => hw (hw'.trans_le s.literalCount_le)]
  | succ step => simp [LayerSchedule.contents, hw]

/-- Each replicated block agrees at every layer with its independent schedule. -/
theorem LayerSchedule.replicate_contents (s : LayerSchedule) {blocks : ℕ}
    (inputs : Fin blocks → Fin s.literalCount → Bool) (step : ℕ) (b : Fin blocks)
    (j : Fin s.width) :
    (s.replicate blocks).contents (s.packBlocks inputs) step (b.val * s.width + j.val) =
      s.contents (inputs b) step j.val := by
  induction step generalizing j with
  | zero =>
    rw [LayerSchedule.contents, dite_eq_left (block_address_lt b j)]
    exact block_packed_bit s inputs b j
  | succ step ih =>
    by_cases hs : step < s.depth
    · have hj := j.isLt
      have hb := block_address_lt b j
      simp only [LayerSchedule.contents, LayerSchedule.replicate, hs, hb, hj, and_self, ite_true,
        block_address_div, block_address_mod, ParallelBitGate.eval_atOffset]
      rw [AddressedGate.eval_restrict]
      congr 1
      funext i
      by_cases hi : i < s.width
      · rw [dite_eq_left hi]
        exact ih ⟨i, hi⟩
      · rw [dite_eq_right hi, contents_zero_outside s (inputs b) step i hi]
    · simp [LayerSchedule.contents, hs]

end RelativizedClasses
