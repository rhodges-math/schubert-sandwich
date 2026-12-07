import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutBootMachine
import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutBootCapacity
import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutRoundBoundary
import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutSlotBounds

/-! # Place the boot and the active circuit loop on their respective work tapes -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- The descriptor and the two fixed integers used by the readout's reset bound. -/
structure ReadoutSetup where
  /-- The looping controller and its descriptor. -/
  controller : IndexedReadoutMachines
  /-- The coefficient of the shared reset capacity. -/
  coefficient : ℕ
  /-- The exponent of the shared reset capacity. -/
  exponent : ℕ

namespace ReadoutSetup

/-- Use the same connection-description machine at boot and in the evaluation loop. -/
noncomputable def boot (s : ReadoutSetup) : ReadoutBootMachines :=
  ⟨s.controller.descriptorTapes, s.controller.descriptor,
    registerTransform readoutDimensionsRequest_mem_FP⟩

/-- The binary capacity transform for the fixed workspace polynomial. -/
noncomputable def capacityTransform (s : ReadoutSetup) :
    RegisterTransform (readoutResetCapacityCode s.coefficient s.exponent) :=
  readoutCapacityCodeTransform s.coefficient s.exponent

/-- The first register in the active readout frame. -/
noncomputable def liveOffset (s : ReadoutSetup) : ℕ := s.boot.count
/-- The first register in the setup scratch block. -/
noncomputable def firstTemp (s : ReadoutSetup) : ℕ := s.liveOffset + s.controller.count

/-- The setup retains the boot block, the loop block, and four short work registers. -/
noncomputable def count (s : ReadoutSetup) : ℕ :=
  s.firstTemp + 4 + initialPackedReadoutTransform.workCount + s.capacityTransform.workCount

/-- Placement of the boot controller in the setup layout. -/
noncomputable def bootSlots (s : ReadoutSetup) : Fin s.boot.count ↪ Fin s.count :=
  ⟨Fin.castLE (by unfold count firstTemp liveOffset; omega), by
    intro i j eq
    have same := congrArg (fun j : Fin s.count => j.val) eq
    exact Fin.ext same⟩

/-- Placement of the readout frame in the setup layout. -/
noncomputable def activeSlots (s : ReadoutSetup) : Fin s.controller.count ↪ Fin s.count :=
  ⟨fun i => ⟨s.liveOffset + i.val, by unfold count firstTemp; have := i.isLt; omega⟩, by
    intro i j eq
    have val := congrArg Fin.val eq
    change s.liveOffset + i.val = s.liveOffset + j.val at val
    exact Fin.ext (by omega)⟩

/-- A register at a given position in the setup scratch block. -/
noncomputable def prepReg (s : ReadoutSetup) (i : Fin 4) : Fin s.count :=
  ⟨s.firstTemp + i.val, by unfold count; have := i.isLt; omega⟩

/-- Register holding the paired header and dimensions. -/
noncomputable def packet (s : ReadoutSetup) : Fin s.count := s.prepReg 0
/-- Register holding the unparked first state word. -/
noncomputable def stateRaw (s : ReadoutSetup) : Fin s.count := s.prepReg 1
/-- Register holding the parked binary capacity code. -/
noncomputable def capacityCode (s : ReadoutSetup) : Fin s.count := s.prepReg 2
/-- Register holding the binary capacity before rewinding. -/
noncomputable def capacityRaw (s : ReadoutSetup) : Fin s.count := s.prepReg 3

/-- The boot block lies strictly before the first setup scratch register. -/
theorem boot_end (s : ReadoutSetup) : 3 ≤ s.boot.count := by
  unfold ReadoutBootMachines.count
  omega

private theorem placement_ne {s : ReadoutSetup} {i j : Fin s.count} (h : i.val ≠ j.val) :
    i ≠ j := fun eq => h (congrArg Fin.val eq)

/-- The packed header and the initial state have distinct registers. -/
theorem packet_ne_stateRaw (s : ReadoutSetup) : s.packet ≠ s.stateRaw :=
  placement_ne (by change s.firstTemp + 0 ≠ s.firstTemp + 1; omega)

/-- The packed header and unparked capacity have distinct registers. -/
theorem packet_ne_capacityRaw (s : ReadoutSetup) : s.packet ≠ s.capacityRaw :=
  placement_ne (by change s.firstTemp + 0 ≠ s.firstTemp + 3; omega)

/-- The work registers used to pack the state and reply. -/
noncomputable def pairSlots (s : ReadoutSetup) : Fin 3 ↪ Fin s.count := by
  let a := s.bootSlots s.boot.headerSlot
  let b := s.bootSlots s.boot.dimensionsSlot
  let c := s.packet
  have low : 3 ≤ s.firstTemp := by
    have := s.boot_end
    unfold firstTemp liveOffset
    omega
  have ab : a ≠ b := by
    intro eq
    have same := congrArg (fun j : Fin s.count => j.val) eq
    change 0 = 2 at same
    contradiction
  have ac : a ≠ c := by
    intro eq
    have same := congrArg (fun j : Fin s.count => j.val) eq
    change 0 = s.firstTemp at same
    omega
  have bc : b ≠ c := by
    intro eq
    have same := congrArg (fun j : Fin s.count => j.val) eq
    change 2 = s.firstTemp at same
    omega
  refine ⟨![a, b, c], ?_⟩
  intro i j equal
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (ab equal)
  · exact False.elim (ac equal)
  · exact False.elim (ab equal.symm)
  · rfl
  · exact False.elim (bc equal)
  · exact False.elim (ac equal.symm)
  · exact False.elim (bc equal.symm)
  · rfl

/-- Placement of the initial-state transform. -/
noncomputable def stateSlots (s : ReadoutSetup) :
    Fin (initialPackedReadoutTransform.workCount + 2) ↪ Fin s.count :=
  registerSlots (s.firstTemp + 4) (by unfold count; omega) s.packet s.stateRaw
    s.packet_ne_stateRaw (by change s.firstTemp + 0 < _; omega)
    (by change s.firstTemp + 1 < _; omega)

/-- Placement of the capacity-code transform. -/
noncomputable def capacitySlots (s : ReadoutSetup) :
    Fin (s.capacityTransform.workCount + 2) ↪ Fin s.count :=
  registerSlots (s.firstTemp + 4 + initialPackedReadoutTransform.workCount)
    (by unfold count; omega) s.packet s.capacityRaw s.packet_ne_capacityRaw
    (by change s.firstTemp + 0 < _; omega) (by change s.firstTemp + 3 < _; omega)

/-- Placement of the binary-to-unary capacity expansion. -/
noncomputable def unarySlots (s : ReadoutSetup) : Fin 2 ↪ Fin s.count := by
  let a := s.capacityCode
  let b := s.activeSlots s.controller.capacitySlot
  have different : a ≠ b := by
    intro eq
    have same := congrArg (fun j : Fin s.count => j.val) eq
    change s.firstTemp + 2 = s.liveOffset + 1 at same
    unfold firstTemp at same
    omega
  refine ⟨![a, b], ?_⟩
  intro i j equal
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (different equal)
  · exact False.elim (different equal.symm)
  · rfl

/-- The exact preprocessor parks the initial active word and the unary reset counter. -/
noncomputable def parkedSetup (s : ReadoutSetup) : TM s.count :=
  seqTM (embedWorkTM s.boot.machine s.bootSlots)
    (seqTM (pairAndTransformRegistersTM initialPackedReadoutTransform s.pairSlots s.stateSlots
      (s.activeSlots s.controller.stateSlot))
      (seqTM (transformRegisterTM s.capacityTransform s.capacitySlots s.capacityCode)
        (embedWorkTM prepareUnaryRegisterTM s.unarySlots)))

end ReadoutSetup

end RelativizedClasses
