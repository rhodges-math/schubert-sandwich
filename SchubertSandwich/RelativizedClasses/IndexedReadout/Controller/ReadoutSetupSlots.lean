import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutSetupLayout

/-! # Disjoint setup registers and active-loop tapes -/

namespace RelativizedClasses

namespace ReadoutSetup

/-- The boot register embedding preserves the local index value. -/
@[simp] private theorem sourceBoot_val (s : ReadoutSetup) (i : Fin s.boot.count) :
    (s.bootSlots i).val = i.val := rfl

/-- The active register embedding shifts by the size of the boot block. -/
@[simp] theorem sourceActive_val (s : ReadoutSetup) (i : Fin s.controller.count) :
    (s.activeSlots i).val = s.liveOffset + i.val := rfl

/-- Index of the paired header and dimensions register. -/
@[simp] private theorem packet_val (s : ReadoutSetup) : s.packet.val = s.firstTemp := rfl
/-- Index of the unparked initial state register. -/
@[simp] private theorem stateRaw_val (s : ReadoutSetup) : s.stateRaw.val = s.firstTemp + 1 := rfl
/-- Index of the parked capacity code register. -/
@[simp] theorem capacityCode_val (s : ReadoutSetup) : s.capacityCode.val = s.firstTemp + 2 := rfl
/-- Index of the unparked capacity code register. -/
@[simp]
private theorem capacityRaw_val (s : ReadoutSetup) : s.capacityRaw.val = s.firstTemp + 3 := rfl

/-- An active register is between the boot and setup scratch blocks. -/
theorem active_bounds (s : ReadoutSetup) (i : Fin s.controller.count) :
    s.liveOffset ≤ (s.activeSlots i).val ∧ (s.activeSlots i).val < s.firstTemp := by
  have bounded := i.isLt
  simp only [sourceActive_val, firstTemp]
  omega

/-- A boot register is outside the active readout frame. -/
theorem boot_outside (s : ReadoutSetup) {i : Fin s.count} (next : s.liveOffset ≤ i.val) :
    i ∉ Set.range s.bootSlots := by
  rintro ⟨j, rfl⟩
  have h := j.isLt
  change s.boot.count ≤ j.val at next
  omega

/-- The paired-header machine touches only its three designated registers. -/
theorem pair_used (s : ReadoutSetup) {i : Fin s.count} (used : i ∈ Set.range s.pairSlots) :
    i.val = 0 ∨ i.val = 2 ∨ i.val = s.firstTemp := by
  obtain ⟨j, rfl⟩ := used
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The initial-state transform touches only its input, result, and scratch registers. -/
theorem state_used (s : ReadoutSetup) {i : Fin s.count} (used : i ∈ Set.range s.stateSlots) :
    i.val = s.firstTemp ∨ i.val = s.firstTemp + 1 ∨ s.firstTemp + 4 ≤ i.val ∧
      i.val < s.firstTemp + 4 + initialPackedReadoutTransform.workCount := by
  obtain eq | eq | bounds := registerSlots_range_bound used
  · exact Or.inl (congrArg (fun slot : Fin s.count => slot.val) eq)
  · exact Or.inr (Or.inl (congrArg (fun slot : Fin s.count => slot.val) eq))
  · exact Or.inr (Or.inr bounds)

/-- The capacity transform touches only its input, result, and scratch registers. -/
theorem capacity_used (s : ReadoutSetup) {i : Fin s.count} (used : i ∈ Set.range s.capacitySlots) :
    i.val = s.firstTemp ∨ i.val = s.firstTemp + 3 ∨
      s.firstTemp + 4 + initialPackedReadoutTransform.workCount ≤ i.val := by
  obtain eq | eq | bounds := registerSlots_range_bound used
  · exact Or.inl (congrArg (fun slot : Fin s.count => slot.val) eq)
  · exact Or.inr (Or.inl (congrArg (fun slot : Fin s.count => slot.val) eq))
  · exact Or.inr (Or.inr bounds.1)

/-- The unary expansion touches only its input and destination registers. -/
theorem unary_used (s : ReadoutSetup) {i : Fin s.count} (used : i ∈ Set.range s.unarySlots) :
    i = s.capacityCode ∨ i = s.activeSlots s.controller.capacitySlot := by
  obtain ⟨j, rfl⟩ := used
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The initial-state transform reads the paired header. -/
@[simp] theorem stateSlots_input (s : ReadoutSetup) :
    s.stateSlots (callbackInputTape initialPackedReadoutTransform.workCount) = s.packet := by
  unfold stateSlots
  exact registerSlots_input ..

/-- The capacity transform reads the paired header. -/
@[simp] theorem capacitySlots_input (s : ReadoutSetup) :
    s.capacitySlots (callbackInputTape s.capacityTransform.workCount) = s.packet := by
  unfold capacitySlots
  exact registerSlots_input ..

/-- Pairing the header and dimensions does not touch the active frame. -/
theorem active_outside_pair (s : ReadoutSetup) (i : Fin s.controller.count) :
    s.activeSlots i ∉ Set.range s.pairSlots := by
  intro used
  have lo := (s.active_bounds i).1
  have hi := (s.active_bounds i).2
  have slots := s.pair_used used
  have h : 3 ≤ s.liveOffset := s.boot_end
  omega

/-- The state transform touches just the state register of the active frame. -/
theorem active_outside_state (s : ReadoutSetup) (i : Fin s.controller.count) :
    s.activeSlots i ∉ Set.range s.stateSlots := by
  intro used
  have hi := (s.active_bounds i).2
  have slots := s.state_used used
  omega

/-- The capacity-code transform does not touch the active frame. -/
theorem active_outside_capacity (s : ReadoutSetup) (i : Fin s.controller.count) :
    s.activeSlots i ∉ Set.range s.capacitySlots := by
  intro used
  have hi := (s.active_bounds i).2
  have slots := s.capacity_used used
  omega

/-- The setup scratch register indices are above the boot and active blocks. -/
theorem temp_bounds (s : ReadoutSetup) : s.liveOffset + 2 ≤ s.firstTemp := by
  have active : 2 ≤ s.controller.count := by unfold IndexedReadoutMachines.count; omega
  unfold firstTemp
  omega

end ReadoutSetup

end RelativizedClasses
