import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Padded.GateMachine
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.PaddedDimensionsMachine
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.InitializeDescriptor

/-! # One padded directory with disjoint common and selected branch registers -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Both padded responses share one compact directory for the unpadded family. -/
structure PaddedDirectoryMachines {family : List Bool → LayerSchedule} (directory : LayerDirectory
    family)
    (power : ℕ) where
  /-- Uniform reservation for the fixed compact shape field writers. -/
  block : ℕ
  /-- Every writer is physically contained in its designated block. -/
  blockFit : ∀ i, (paddedDirectoryField directory i).writer.workCount + 2 ≤ block
  /-- The original gate descriptor and the exact two-flag machine. -/
  gate : PaddedGateMachines family

namespace PaddedDirectoryMachines

variable {family : List Bool → LayerSchedule} {h : LayerDirectory family} {power : ℕ}

/-- The compact shape field program keeps the original shape on its first tape. -/
abbrev fieldCount (m : PaddedDirectoryMachines h power) : ℕ :=
  arithmeticTapeCount 5 5 m.block

/-- Preserve four raw fields with compact arithmetic beyond them. -/
abbrev commonCount (m : PaddedDirectoryMachines h power) : ℕ :=
  4 + (m.fieldCount - 1)

/-- Only the selected response needs its remaining work tapes. -/
noncomputable abbrev branchCount (m : PaddedDirectoryMachines h power) : ℕ :=
  max (paddedDimensionsTapeCount power) m.gate.count

/-- The fixed total tape count of the padded directory. -/
noncomputable abbrev count (m : PaddedDirectoryMachines h power) : ℕ :=
  m.commonCount + m.branchCount

/-- Decode the shape, query tag, layer, and possibly widened wire. -/
noncomputable abbrev parsed (m : PaddedDirectoryMachines h power) : Fin 4 ↪ Fin m.count :=
  tapeSlice 0 _ _ (by unfold count commonCount; omega)

/-- All compact fields borrow the original shape without canonicalizing its contents. -/
noncomputable abbrev fieldSlots (m : PaddedDirectoryMachines h power) : Fin m.fieldCount ↪
    Fin m.count :=
  borrowTapes (tapeSlice 0 1 _ (by unfold count commonCount; omega)) 4
    (by change m.commonCount ≤ m.count; unfold count; omega) (fun i => by
      change 0 + i.val < 4
      have hi := i.isLt
      omega)

/-- The old count and width fields occupy the compact producer's first five results. -/
noncomputable abbrev field (m : PaddedDirectoryMachines h power) (i : Fin 5) : Fin m.count :=
  m.fieldSlots (arithmeticFieldTarget (by decide : 5 ≤ 5) i)

/-- The compact field slots lie adjacent to the four raw fields. -/
theorem fieldVal (m : PaddedDirectoryMachines h power) (i : Fin 5) :
    (m.field i).val = 4 + i.val := by
  have lower : 1 ≤ (arithmeticFieldTarget (block := m.block) (by decide : 5 ≤ 5) i).val := by
    change 1 ≤ 1 + i.val
    omega
  rw [borrowTapes_scratch _ _ _ _ lower]
  change 4 + (1 + i.val - 1) = 4 + i.val
  omega

private theorem commonRoom (m : PaddedDirectoryMachines h power) : 9 ≤ m.commonCount := by
  unfold commonCount fieldCount arithmeticTapeCount
  omega

/-- The dimensions machine uses the compact base, prefix and fixed one bit. -/
noncomputable def dimInputs (m : PaddedDirectoryMachines h power) : Fin 3 ↪ Fin m.count := by
  let stored : List (Fin m.count) := [m.field 0, m.field 1, m.field 4]
  have unique : stored.Nodup := by
    apply List.Nodup.of_map Fin.val
    simp only [stored, List.map_cons, List.map_nil, fieldVal, Fin.val_zero]
    decide
  exact ⟨fun i => stored.get i, List.nodup_iff_injective_get.mp unique⟩

/-- The gate branch sees the raw three fields and the precomputed old width. -/
noncomputable def gateInputs (m : PaddedDirectoryMachines h power) : Fin 6 ↪ Fin m.count := by
  let stored : List (Fin m.count) :=
    [m.parsed 0, m.parsed 2, m.parsed 3, m.field 2, m.field 3, m.field 4]
  have unique : stored.Nodup := by
    apply List.Nodup.of_map Fin.val
    simp only [stored, List.map_cons, List.map_nil, fieldVal, tapeSlice_val, Nat.zero_add]
    decide
  exact ⟨fun i => stored.get i, List.nodup_iff_injective_get.mp unique⟩

/-- The borrowed dimensions words are strictly before the private scratch. -/
theorem dimInput_before (m : PaddedDirectoryMachines h power) (i : Fin 3) :
    (m.dimInputs i).val < m.commonCount := by
  have room := m.commonRoom
  fin_cases i
  · change (m.field 0).val < m.commonCount
    rw [m.fieldVal]
    omega
  · change (m.field 1).val < m.commonCount
    rw [m.fieldVal]
    omega
  · change (m.field 4).val < m.commonCount
    rw [m.fieldVal]
    omega

/-- The borrowed gate words are strictly before their private scratch. -/
theorem gateInput_before (m : PaddedDirectoryMachines h power) (i : Fin 6) :
    (m.gateInputs i).val < m.commonCount := by
  have room := m.commonRoom
  fin_cases i
  · change 0 < m.commonCount
    omega
  · change 2 < m.commonCount
    omega
  · change 3 < m.commonCount
    omega
  · change (m.field 2).val < m.commonCount
    rw [m.fieldVal]
    omega
  · change (m.field 3).val < m.commonCount
    rw [m.fieldVal]
    omega
  · change (m.field 4).val < m.commonCount
    rw [m.fieldVal]
    omega

/-- The only additional dimensions workspace is the selected private block. -/
noncomputable abbrev dimSlots (m : PaddedDirectoryMachines h power) :
    Fin (paddedDimensionsTapeCount power) ↪ Fin m.count :=
  borrowTapes m.dimInputs m.commonCount (by
    have lower : paddedDimensionsTapeCount power ≤ m.branchCount := le_max_left _ _
    change m.commonCount + (paddedDimensionsTapeCount power - 3) ≤ m.commonCount + m.branchCount
    omega) m.dimInput_before

/-- The old descriptor private allocation is present only in the selected gate branch. -/
noncomputable abbrev gateSlots (m : PaddedDirectoryMachines h power) : Fin m.gate.count ↪
    Fin m.count :=
  borrowTapes m.gateInputs m.commonCount (by
    have lower : m.gate.count ≤ m.branchCount := le_max_right _ _
    change m.commonCount + (m.gate.count - 6) ≤ m.commonCount + m.branchCount
    omega) m.gateInput_before

/-- The tag selects one of the two concrete response programs. -/
noncomputable def branch (m : PaddedDirectoryMachines h power) (tag : List Bool) : TM m.count :=
  if tag.headD false then embedWorkTM m.gate.machine m.gateSlots
  else embedWorkTM (paddedDimensionsTM power) m.dimSlots

end PaddedDirectoryMachines

end RelativizedClasses
