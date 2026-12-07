import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.DeformBank.Core

/-! # Exact modular words in the inner feasibility deformation -/

namespace RelativizedClasses

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private def deformationOperands {q rows : ℕ} (p r : ℕ → ℕ → Word q)
    (cell : Fin (rows * 2 ^ q)) : Fin (wordSubtractSchedule q).literalCount → Bool :=
  let row := cell.val / 2 ^ q
  let slot := cell.val % 2 ^ q
  carryInputs (modularBit (r row slot)) (modularBit (p row slot))

private theorem stationarityDeformationRoute_packed {q rows : ℕ}
    {moment : ℕ → ℕ → ℕ → AddressedGate} {read : ℕ → Bool} {p r : ℕ → ℕ → Word q}
    (hp : ∀ (row : Fin rows) (slot bit : Fin (2 ^ q)),
      read ((row.val * 2 ^ q + slot.val) * 2 ^ q + bit.val) =
        modularBit (p row.val slot.val) bit)
    (hr : ∀ (row : Fin rows) (slot bit : Fin (2 ^ q)),
      (moment row.val slot.val bit.val).eval read = modularBit (r row.val slot.val) bit) :
    (fun i : Fin (stationarityDeformationCore q rows).literalCount =>
      (stationarityDeformationRoute q moment i.val).eval read) =
      (wordSubtractSchedule q).packBlocks (deformationOperands p r) := by
  funext i
  obtain ⟨cell, b, hi⟩ := exists_block_address i
  obtain ⟨row, slot, hc⟩ := exists_block_address cell
  have hd : cell.val / 2 ^ q = row.val := hc ▸ block_address_div row slot
  have hm : cell.val % 2 ^ q = slot.val := hc ▸ block_address_mod row slot
  simp only [stationarityDeformationRoute, LayerSchedule.packBlocks, hi, block_address_div cell b,
    block_address_mod cell b, deformationOperands, hd, hm]
  by_cases h : b.val < 2 * 2 ^ q
  · have hLit : b.val < (wordSubtractSchedule q).literalCount := h
    rw [dite_eq_left hLit, carryInputs]
    by_cases hb : b.val < 2 ^ q
    · rw [ite_eq_left hb, dite_eq_left hb]
      exact hr row slot ⟨b.val, hb⟩
    · rw [ite_eq_right hb, ite_eq_left h, dite_eq_right hb, AddressedGate.eval]
      conv_lhs => rw [hc]
      exact hp row slot ⟨b.val - 2 ^ q, by omega⟩
  · have hLit : ¬ b.val < (wordSubtractSchedule q).literalCount := h
    have hb : ¬ b.val < 2 ^ q := by omega
    rw [ite_eq_right hb, ite_eq_right h, dite_eq_right hLit, AddressedGate.eval]

/-- At each active output slot the constant term is the original coefficient and
the linear term is the modular difference. The other slots are zero. -/
theorem stationarityDeformationBank_contents {source : LayerSchedule} {q rows radix : ℕ}
    {active : ℕ → Bool} {moment : ℕ → ℕ → ℕ → AddressedGate}
    (input : Fin source.literalCount → Bool) (p r : ℕ → ℕ → Word q)
    (hp : ∀ (row : Fin rows) (slot bit : Fin (2 ^ q)),
      source.contents input source.depth ((row.val * 2 ^ q + slot.val) * 2 ^ q + bit.val) =
        modularBit (p row.val slot.val) bit)
    (hr : ∀ (row : Fin rows) (slot bit : Fin (2 ^ q)),
      (moment row.val slot.val bit.val).eval (source.contents input source.depth) =
        modularBit (r row.val slot.val) bit)
    (row : Fin rows) (slot bit : Fin (2 ^ q)) :
    let bank := stationarityDeformationBank source q rows radix active moment
    let base := slot.val / radix
    bank.contents input bank.depth ((row.val * 2 ^ q + slot.val) * 2 ^ q + bit.val) =
      if active row.val then
        if slot.val % radix = 0 then modularBit (p row.val base) bit
        else if slot.val % radix = 1 then modularBit (r row.val base - p row.val base) bit
        else false
      else false := by
  intro bank base
  let N := 2 ^ q
  let S := wordSubtractSchedule q
  let core := stationarityDeformationCore q rows
  let size := (rows * N) * N
  let inRoute := stationarityDeformationRoute q moment
  let frame := source.routeInto (core.carryAlong size) (core.carryRoute inRoute AddressedGate.copy)
  let outRoute := stationarityDeformationOutput q rows radix active
  let read := source.contents input source.depth
  let words := S.packBlocks (deformationOperands p r (rows := rows))
  let saved (i : Fin size) := read i.val
  let cell : Fin (rows * N) := ⟨row.val * N + slot.val, block_address_lt row slot⟩
  let addr : Fin size := ⟨cell.val * N + bit.val, block_address_lt cell bit⟩
  let j : Fin N := ⟨base, (Nat.div_le_self _ _).trans_lt slot.isLt⟩
  let target : Fin (rows * N) := ⟨row.val * N + j.val, block_address_lt row j⟩
  have frameEq : frame.contents input frame.depth =
      (core.carryAlong size).contents (core.carryInputs words saved) core.depth := by
    dsimp only [frame, inRoute, words, saved, read, S]
    rw [LayerSchedule.routeCarryAlong_contents, stationarityDeformationRoute_packed hp hr]
    simp only [AddressedGate.eval]
  change (frame.routeInto (bitSource size) outRoute).contents input bank.depth addr.val = _
  rw [LayerSchedule.routeInto_contents, bitSource_contents _ addr]
  change (outRoute (cell.val * N + bit.val)).eval (frame.contents input frame.depth) = _
  simp only [outRoute, stationarityDeformationOutput]
  rw [show (cell.val * N + bit.val) / 2 ^ q = cell.val from block_address_div cell bit,
    show (cell.val * N + bit.val) % 2 ^ q = bit.val from block_address_mod cell bit,
    show cell.val / 2 ^ q = row.val from block_address_div row slot,
    show cell.val % 2 ^ q = slot.val from block_address_mod row slot]
  by_cases ha : active row.val = true
  · rw [ite_eq_left ha, ite_eq_left ha]
    by_cases hzero : slot.val % radix = 0
    · rw [ite_eq_left hzero, ite_eq_left hzero, AddressedGate.eval, frameEq]
      let i : Fin size := ⟨target.val * N + bit.val, block_address_lt target bit⟩
      change (core.carryAlong size).contents (core.carryInputs words saved) core.depth
        (core.width + i.val) = _
      rw [core.carryAlong_retained words saved le_rfl i]
      exact hp row j bit
    · rw [ite_eq_right hzero, ite_eq_right hzero]
      by_cases hone : slot.val % radix = 1
      · rw [ite_eq_left hone, ite_eq_left hone, AddressedGate.eval, frameEq]
        let i := bit.castLE S.resultCount_le
        change (core.carryAlong size).contents (core.carryInputs words saved) core.depth
          (target.val * S.width + i.val) = _
        rw [core.carryAlong_core words saved (block_address_lt target i)]
        change (S.replicate (rows * N)).contents words S.depth (target.val * S.width + i.val) = _
        rw [S.replicate_contents (deformationOperands p r) S.depth target i]
        change S.contents (deformationOperands p r target) S.depth bit.val = _
        rw [← S.eval_eq_contents (deformationOperands p r target) bit]
        simp only [deformationOperands, show target.val / 2 ^ q = row.val from block_address_div
          row j,
          show target.val % 2 ^ q = j.val from block_address_mod row j]
        exact wordSubtractSchedule_eval _ _ bit
      · rw [ite_eq_right hone, ite_eq_right hone, AddressedGate.eval]
  · rw [ite_eq_right ha, ite_eq_right ha, AddressedGate.eval]

end RelativizedClasses
