import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelBlocks

/-! # Disjoint schedules with common register dimensions -/

namespace RelativizedClasses

/-- Use one schedule per block with the same reserved width and depth. -/
abbrev parallelScheduleFamily (family : ℕ → LayerSchedule) (blocks width depth : ℕ) :
    LayerSchedule where
  width := blocks * width
  depth := depth
  literalCount := blocks * width
  resultCount := blocks * width
  literalCount_le := le_rfl
  resultCount_le := le_rfl
  gate step wire :=
    (((family (wire / width)).gate step (wire % width)).restrict width).atOffset
      (wire / width * width)

private def parallelScheduleBlock {blocks width : ℕ} (wire : Fin (blocks * width)) : Fin blocks :=
  ⟨wire.val / width, (Nat.div_lt_iff_lt_mul (by
    by_contra! h
    have hw : width = 0 := by omega
    have hz : blocks * width = 0 := by rw [hw, Nat.mul_zero]
    have hlt : wire.val < blocks * width := wire.isLt
    exact Nat.not_lt_zero _ (hlt.trans_le hz.le))).mpr wire.isLt⟩

/-- Place each member's prefix in its reserved block. -/
def parallelScheduleInputs {family : ℕ → LayerSchedule} {blocks width : ℕ}
    (inputs : ∀ b : Fin blocks, Fin (family b.val).literalCount → Bool)
    (wire : Fin (blocks * width)) : Bool :=
  let b := parallelScheduleBlock wire
  (family b.val).contents (inputs b) 0 (wire.val % width)

/-- Each block evolves as its independently evaluated schedule. -/
theorem parallelScheduleFamily_contents {family : ℕ → LayerSchedule} {blocks width depth : ℕ}
    (hwidth : ∀ b : Fin blocks, (family b.val).width = width)
    (hdepth : ∀ b : Fin blocks, (family b.val).depth = depth)
    (inputs : ∀ b : Fin blocks, Fin (family b.val).literalCount → Bool)
    (step : ℕ) (b : Fin blocks) (i : Fin width) :
    (parallelScheduleFamily family blocks width depth).contents (parallelScheduleInputs inputs)
      step (b.val * width + i.val) =
      (family b.val).contents (inputs b) step i.val := by
  let S := parallelScheduleFamily family blocks width depth
  let input := parallelScheduleInputs (width := width) inputs
  induction step generalizing i with
  | zero =>
    let slot : Fin (blocks * width) := ⟨b.val * width + i.val, block_address_lt b i⟩
    have hb : parallelScheduleBlock slot = b := Fin.ext (block_address_div b i)
    change S.contents input 0 slot.val = _
    rw [LayerSchedule.contents, dite_eq_left slot.isLt]
    change (family (parallelScheduleBlock slot).val).contents (inputs (parallelScheduleBlock slot))
      0 (slot.val % width) = _
    rw [hb, show slot.val % width = i.val from block_address_mod b i]
  | succ step ih =>
    change S.contents input (step + 1) _ = _
    have hb := block_address_lt b i
    have hd := block_address_div b i
    have hm := block_address_mod b i
    have hi : i.val < (family b.val).width := (hwidth b).symm ▸ i.isLt
    by_cases hs : step < depth
    · have hs' : step < (family b.val).depth := (hdepth b).symm ▸ hs
      rw [LayerSchedule.contents, ite_eq_left (show step < S.depth ∧ _ from ⟨hs, hb⟩),
        LayerSchedule.contents, ite_eq_left ⟨hs', hi⟩]
      change ((((family ((b.val * width + i.val) / width)).gate step
        ((b.val * width + i.val) % width)).restrict width).atOffset
        ((b.val * width + i.val) / width * width)).eval (S.contents input step) = _
      rw [hd, hm, ParallelBitGate.eval_atOffset, AddressedGate.eval_restrict]
      congr 1
      funext wire
      by_cases h : wire < width
      · rw [dite_eq_left h]
        exact ih ⟨wire, h⟩
      · rw [dite_eq_right h, contents_zero_outside _ _ _ _ (by rwa [hwidth b])]
    · have hs' : ¬ step < (family b.val).depth := by rwa [hdepth b]
      simp [S, LayerSchedule.contents, hs, hs']

end RelativizedClasses
