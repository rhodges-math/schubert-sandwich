import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Padded.Capacity

/-! # Borrow the exact branch operands after advancing the raw tag -/

namespace RelativizedClasses

open Complexity Complexity.TM

namespace PaddedDirectoryMachines

variable {family : List Bool → LayerSchedule} {h : LayerDirectory family} {power : ℕ}

private theorem dimInput_offTag (m : PaddedDirectoryMachines h power) (i : Fin 3) :
    m.dimInputs i ≠ m.parsed 1 := by
  intro eq
  have value := congrArg Fin.val eq
  fin_cases i
  · change (m.field 0).val = 1 at value
    rw [m.fieldVal] at value
    omega
  · change (m.field 1).val = 1 at value
    rw [m.fieldVal] at value
    omega
  · change (m.field 4).val = 1 at value
    rw [m.fieldVal] at value
    omega

private theorem gateInput_offTag (m : PaddedDirectoryMachines h power) (i : Fin 6) :
    m.gateInputs i ≠ m.parsed 1 := by
  intro eq
  have value := congrArg Fin.val eq
  fin_cases i
  · exact (by decide : (0 : ℕ) ≠ 1) value
  · exact (by decide : (2 : ℕ) ≠ 1) value
  · exact (by decide : (3 : ℕ) ≠ 1) value
  · change (m.field 2).val = 1 at value
    rw [m.fieldVal] at value
    omega
  · change (m.field 3).val = 1 at value
    rw [m.fieldVal] at value
    omega
  · change (m.field 4).val = 1 at value
    rw [m.fieldVal] at value
    omega

private theorem keptAfterTag (m : PaddedDirectoryMachines h power) (first : MachineTapes m.count)
    (i : Fin m.count) (outside : i ≠ m.parsed 1) :
    (advanceTagFrame first (m.parsed 1) 1).work i = first.work i :=
  MachineTapes.setWork_elsewhere _ outside _

private theorem freshAfterTag (m : PaddedDirectoryMachines h power) (first : MachineTapes m.count)
    {shape : List Bool} {query : Option (List Bool × List Bool)} (prepared : m.Prepared first
      shape query)
    (i : Fin m.count) (late : m.commonCount ≤ i.val) :
    (advanceTagFrame first (m.parsed 1) 1).work i = parkedBlank := by
  have apart : i ≠ m.parsed 1 := by
    intro eq
    rw [eq] at late
    change 4 + (m.fieldCount - 1) ≤ 1 at late
    omega
  exact (m.keptAfterTag first i apart).trans (prepared.blank i late)

/-- The six gate input slots are resolved into three raw and three compact field tapes. -/
theorem gateOffer (m : PaddedDirectoryMachines h power) (first : MachineTapes m.count)
    (shape : List Bool) (layer wire : ℕ)
    (prepared : m.Prepared first shape (some (layer.bits, wire.bits))) :
    m.gate.Start ((advanceTagFrame first (m.parsed 1) 1).atSlots m.gateSlots) shape layer wire := by
  let entry := advanceTagFrame first (m.parsed 1) 1
  have resolved (i : Fin 6) :
      m.gateSlots (m.gate.live (Fin.castLE (by decide : 6 ≤ 12) i)) = m.gateInputs i := by
    have below : (m.gate.live (Fin.castLE (by decide : 6 ≤ 12) i)).val < 6 := by
      simpa only [tapeSlice_val, Nat.zero_add, Fin.val_castLE] using i.isLt
    rw [borrowTapes_input _ _ _ _ below]
    apply congrArg m.gateInputs
    exact Fin.ext (Nat.zero_add _)
  refine ⟨?_, ?_⟩
  · intro i
    change entry.work (m.gateSlots (m.gate.live (Fin.castLE (by decide : 6 ≤ 12) i))) = _
    rw [resolved i]
    have keep := m.keptAfterTag first (m.gateInputs i) (m.gateInput_offTag i)
    apply keep.trans
    fin_cases i
    · exact prepared.raw 0
    · exact prepared.raw 2
    · exact prepared.raw 3
    · exact prepared.fields 2
    · exact prepared.fields 3
    · exact prepared.fields 4
  · intro i after
    have place : (m.gateSlots i).val = m.commonCount + (i.val - 6) := borrowTapes_scratch _
      _ _ _ after
    exact m.freshAfterTag first prepared _ (by omega)

/-- The dimensions machine's three inputs retain the base, prefix, and fixed one. -/
theorem dimensionsOffer (m : PaddedDirectoryMachines h power) (first : MachineTapes m.count)
    (shape : List Bool) (prepared : m.Prepared first shape none) :
    let entry := (advanceTagFrame first (m.parsed 1) 1).atSlots m.dimSlots
    entry.work ⟨0, by unfold paddedDimensionsTapeCount; omega⟩ = registerWord (directoryPaddingBase
      family shape).bits ∧
    entry.work ⟨1, by unfold paddedDimensionsTapeCount; omega⟩ = registerWord
      (directoryDimensionsPrefix (family shape)) ∧
    entry.work ⟨2, by unfold paddedDimensionsTapeCount; omega⟩ = registerWord [true] ∧
    (∀ i, 3 ≤ i.val → entry.work i = parkedBlank) := by
  let entry := advanceTagFrame first (m.parsed 1) 1
  have dimensionRoom : 3 ≤ paddedDimensionsTapeCount power := by
    unfold paddedDimensionsTapeCount
    omega
  have resolved (i : Fin 3) : m.dimSlots (Fin.castLE dimensionRoom i) = m.dimInputs i := by
    have below : (Fin.castLE dimensionRoom i).val < 3 := i.isLt
    rw [borrowTapes_input _ _ _ _ below]
    apply congrArg m.dimInputs
    exact Fin.ext rfl
  have keep (i : Fin 3) :
      entry.work (m.dimSlots (Fin.castLE dimensionRoom i)) = first.work (m.dimInputs i) :=
    (congrArg entry.work (resolved i)).trans
      (m.keptAfterTag first _ (m.dimInput_offTag i))
  refine ⟨(keep 0).trans (prepared.fields 0), (keep 1).trans (prepared.fields 1),
    (keep 2).trans (prepared.fields 4), ?_⟩
  intro i after
  have place : (m.dimSlots i).val = m.commonCount + (i.val - 3) := borrowTapes_scratch _ _ _ _ after
  exact m.freshAfterTag first prepared _ (by omega)

end PaddedDirectoryMachines

end RelativizedClasses
