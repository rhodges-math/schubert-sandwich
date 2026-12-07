import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutSetupSlots
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.PreparedReadoutDecision
import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutCleanupCycle
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RunRegisterBounds

/-! # Start the loop with its ordinary packed frame and one unary reset register -/

namespace RelativizedClasses

open Complexity Complexity.TM

namespace ReadoutSetup

/-- The short-word sizes and running-time budgets for the once-only startup. -/
structure SetupBudget (s : ReadoutSetup) (circuit : ParallelBitCircuit) (shape : List Bool)
    (index : Fin circuit.resultCount) (callbackConstant peak : ℕ) : Prop where
  /-- Do not charge the boot's opaque descriptor by its running time. -/
  bootFit : (s.boot.spacePolynomial callbackConstant).eval
    (circuit.addressSpace shape.length) ≤ peak
  /-- Pair the two short words without scanning the literal tape. -/
  pairTime : pairInputWorkTime (pair shape index.val.bits) circuit.dimensions + 1 ≤ peak
  /-- The paired word fits both transform calls. -/
  packetFit : (pair (pair shape index.val.bits) circuit.dimensions).length ≤ peak
  /-- Time to write the initial compact frame. -/
  frameTime : 1 + initialPackedReadoutTransform.timeBound.eval
    (pair (pair shape index.val.bits) circuit.dimensions).length ≤ peak
  /-- The first active word fits its setup register. -/
  frameFit : (initialPackedReadoutFrame (pair (pair shape index.val.bits)
    circuit.dimensions)).length + 1 ≤ peak
  /-- The second transform computes the capacity in binary. -/
  capacityTime : 1 + s.capacityTransform.timeBound.eval
    (pair (pair shape index.val.bits) circuit.dimensions).length ≤ peak
  /-- The capacity code fits the short setup register. -/
  capacityFit : (readoutResetCapacityCode s.coefficient s.exponent (pair
    (pair shape index.val.bits) circuit.dimensions)).length + 1 ≤ peak
  /-- Physical unary conversion charges exactly the converted capacity. -/
  expandFit : 2 * (s.coefficient * readoutWorkspaceScale circuit shape ^ s.exponent +
    (readoutResetCapacityCode s.coefficient s.exponent (pair
      (pair shape index.val.bits) circuit.dimensions)).length + 4) + 2 ≤ peak

/-- The setup leaves the active block on the exact parked loop checkpoint. -/
theorem parkedSetup_run (s : ReadoutSetup) (circuit : ParallelBitCircuit) (shape : List Bool)
    (index : Fin circuit.resultCount) (literals : List Bool) (callbackConstant peak : ℕ)
    (writes : TranscribesWithin s.controller.descriptor (pair shape [false]) circuit.dimensions
      (callbackConstant * circuit.addressSpace shape.length))
    (budget : SetupBudget s circuit shape index callbackConstant peak) :
    let raw := indexedReadRequest shape index.val literals
    let packet := pair (pair shape index.val.bits) circuit.dimensions
    let word := initialPackedReadoutFrame packet
    let capacity := s.coefficient * readoutWorkspaceScale circuit shape ^ s.exponent
    ∃ last, WorkspaceBetween s.parkedSetup (parkedMachineTapes s.count raw)
        last raw.length (3 * peak + 5) ∧ last.Parked ∧ last.Markers ∧
      last = (s.controller.boundary raw word capacity).embed s.activeSlots last.work := by
  let raw := indexedReadRequest shape index.val literals
  let input := registerWord raw
  let header := pair shape index.val.bits
  let packet := pair header circuit.dimensions
  let word := initialPackedReadoutFrame packet
  let capCode := readoutResetCapacityCode s.coefficient s.exponent packet
  let cap := s.coefficient * readoutWorkspaceScale circuit shape ^ s.exponent
  have peakPos : 1 ≤ peak := by have := budget.expandFit; omega
  have rightHead : input.head ≤ raw.length + 1 := by change 1 ≤ _; omega
  obtain ⟨bootLast, bootRun, bootInput, bootOutput, bootParked, bootMarkers, bootHeader,
    bootDims⟩ := s.boot.run circuit shape index literals callbackConstant writes
  let booted := bootLast.embed s.bootSlots (fun _ => parkedBlank)
  have bootBound := bootRun.mono budget.bootFit
  have oneRun := bootBound.embed s.bootSlots (fun _ => parkedBlank)
    (fun _ _ => registerWord_parked []) (fun _ _ => peakPos)
  have entry : (s.boot.entry raw).embed s.bootSlots (fun _ => parkedBlank) =
      parkedMachineTapes s.count raw := by
    refine MachineTapes.ext_work ?_ ?_ ?_
    · rfl
    · intro i
      by_cases used : i ∈ Set.range s.bootSlots
      · obtain ⟨j, rfl⟩ := used
        rw [MachineTapes.embed_at]
        rfl
      · exact MachineTapes.embed_outside _ _ _ used
    · rfl
  rw [entry] at oneRun
  have bootholes (i : Fin s.count) (next : s.liveOffset ≤ i.val) :
      booted.work i = parkedBlank :=
    MachineTapes.embed_outside _ _ _ (s.boot_outside next)
  have bootedFit : booted.RegistersFit peak := by
    apply oneRun.registersFit
    intro i
    exact ⟨peakPos, fun j far => registerWord_blank_after (word := []) j (by simp; omega)⟩
  have bootedParked : booted.Parked := by
    refine ⟨bootParked.1, fun i => ?_, bootParked.2.2⟩
    by_cases used : i ∈ Set.range s.bootSlots
    · obtain ⟨j, rfl⟩ := used
      change Parked ((bootLast.embed s.bootSlots _).work (s.bootSlots j))
      rw [MachineTapes.embed_at]
      exact bootParked.2.1 j
    · change Parked ((bootLast.embed s.bootSlots _).work i)
      rw [MachineTapes.embed_outside _ _ _ used]
      exact registerWord_parked []
  have originMarkers : (parkedMachineTapes s.count raw).Markers :=
    ⟨registerWord_invariant raw, fun _ => registerWord_invariant [], registerWord_invariant []⟩
  have bootedMarkers := oneRun.markers originMarkers
  have pairedInput : readoutCallRequest s.stateSlots = s.pairSlots 2 := by
    exact s.stateSlots_input
  have frameBlock (j : Fin (initialPackedReadoutTransform.workCount + 2))
      (other : j ≠ callbackInputTape initialPackedReadoutTransform.workCount) :
      s.stateSlots j ∉ Set.range s.pairSlots := by
    intro used
    have both := s.pair_used used
    have scope := s.state_used (Set.mem_range_self j)
    have noPacket : (s.stateSlots j).val ≠ s.firstTemp := fun binds =>
      other (s.stateSlots.injective ((Fin.ext binds).trans s.stateSlots_input.symm))
    have hi := s.temp_bounds
    have lo : 3 ≤ s.liveOffset := s.boot_end
    omega
  have savedHeader : booted.work (s.pairSlots 0) = registerWord header := by
    change (bootLast.embed s.bootSlots _).work (s.bootSlots s.boot.headerSlot) = _
    rw [MachineTapes.embed_at]
    exact bootHeader
  have savedDims : booted.work (s.pairSlots 1) = registerWord circuit.dimensions := by
    change (bootLast.embed s.bootSlots _).work (s.bootSlots s.boot.dimensionsSlot) = _
    rw [MachineTapes.embed_at]
    exact bootDims
  have stageBlank (j : Fin (initialPackedReadoutTransform.workCount + 2))
      (_ : j ≠ callbackInputTape initialPackedReadoutTransform.workCount) :
      booted.work (s.stateSlots j) = parkedBlank := by
    apply bootholes
    have scope := s.state_used (Set.mem_range_self j)
    have hi := s.temp_bounds
    omega
  have bootedHead : booted.input.head ≤ raw.length + 1 := by
    change bootLast.input.head ≤ raw.length + 1
    rw [bootInput]
    exact rightHead
  obtain ⟨framed, frameRun, frameParked, frameMarkers, frameFit, frameInput, frameOutput,
    startStored, packetStored, keepFramed⟩ :=
    pairAndTransformRegisters_between initialPackedReadoutTransform s.pairSlots s.stateSlots
      (s.activeSlots s.controller.stateSlot) pairedInput frameBlock
      (s.active_outside_pair _) (s.active_outside_state _) booted header circuit.dimensions
      raw.length peak bootedParked bootedMarkers bootedFit bootedHead
      bootOutput savedHeader savedDims (bootholes _ (by
        change s.liveOffset ≤ s.firstTemp
        have := s.temp_bounds
        omega)) (bootholes _ (s.active_bounds _).1) stageBlank budget.pairTime budget.packetFit
      budget.frameTime budget.frameFit
  have activeKeep (i : Fin s.controller.count) (away : i ≠ s.controller.stateSlot) :
      framed.work (s.activeSlots i) = parkedBlank := by
    rw [keepFramed _ (s.active_outside_pair i) (s.active_outside_state i)
      (fun equal => away (s.activeSlots.injective equal))]
    exact bootholes _ (s.active_bounds i).1
  have capBlank : framed.work s.capacityCode = parkedBlank := by
    have lo := s.temp_bounds
    have hBoot : 3 ≤ s.liveOffset := s.boot_end
    have active := (s.active_bounds s.controller.stateSlot).2
    rw [keepFramed _ (by intro h; have := s.pair_used h; simp at this; omega)
      (by intro h; have := s.state_used h; simp at this)
      (by
        intro equal
        have smaller := (s.active_bounds s.controller.stateSlot).2
        rw [← equal, capacityCode_val] at smaller
        omega)]
    exact bootholes _ (by simp; omega)
  have codeOutside : s.capacityCode ∉ Set.range s.capacitySlots := by
    intro h
    have := s.capacity_used h
    simp at this
    omega
  have capacityReady := ready_applyPre s.capacityTransform.machine s.capacitySlots framed packet
    (by rw [s.capacitySlots_input]; exact packetStored) (by
      intro i used usedOnly
      rw [s.capacitySlots_input] at usedOnly
      have scope := s.capacity_used used
      have lo := s.temp_bounds
      have hBoot : 3 ≤ s.liveOffset := s.boot_end
      have hActive := (s.active_bounds s.controller.stateSlot).2
      have notPacket : i.val ≠ s.firstTemp := fun h => usedOnly (Fin.ext h)
      rw [keepFramed _ (by intro h; have := s.pair_used h; omega)
        (by intro h; have := s.state_used h; omega)
        (by intro h; have := congrArg Fin.val h; omega)]
      exact bootholes _ (by omega))
  obtain ⟨bounded, codeRun, boundParked, boundMarkers, boundFit, boundInput, boundOutput, _,
    codeStored, keepCode⟩ :=
    transformRegister_run s.capacityTransform s.capacitySlots s.capacityCode codeOutside framed
      raw.length peak packet frameParked frameMarkers frameFit
      (by rw [frameInput]; exact bootedHead)
      frameOutput capBlank capacityReady budget.packetFit budget.capacityTime budget.capacityFit
  have newInput : bounded.input = registerWord raw := boundInput.trans (frameInput.trans bootInput)
  have unaryBudget : 2 * (Nat.fromBitsLE capCode + capCode.length + 4) + 2 ≤ peak := by
    unfold capCode
    rw [readoutResetCapacityCode_exact]
    exact budget.expandFit
  have preserveActive (i : Fin s.controller.count) :
      bounded.work (s.activeSlots i) = framed.work (s.activeSlots i) :=
    keepCode _ (s.active_outside_capacity i) (by
      intro equal
      have ordered := (s.active_bounds i).2
      rw [equal, capacityCode_val] at ordered
      omega)
  obtain ⟨unaryLast, expanded, unaryInput, unaryOutput, unaryCounter, unaryParked, unaryMarkers⟩ :=
    prepareUnaryRegister_run bounded.input boundParked.1 boundMarkers.1 capCode raw.length
      (by rw [newInput]; exact rightHead)
  have unaryStart :
      (prepareUnaryRegisterEntry bounded.input capCode).embed s.unarySlots bounded.work =
        bounded := by
    refine MachineTapes.ext_work ?_ ?_ ?_
    · rfl
    · intro i
      by_cases used : i ∈ Set.range s.unarySlots
      · obtain ⟨j, rfl⟩ := used
        rw [MachineTapes.embed_at]
        fin_cases j
        · exact codeStored.symm
        · change parkedBlank = bounded.work (s.activeSlots s.controller.capacitySlot)
          rw [preserveActive]
          exact (activeKeep _ s.controller.state_ne_capacity.symm).symm
      · exact MachineTapes.embed_outside _ _ _ used
    · exact boundOutput.symm
  have finalRun := (expanded.mono unaryBudget).embed s.unarySlots bounded.work
    (fun i _ => boundParked.2.1 i) (fun i _ => (boundFit i).1)
  rw [unaryStart] at finalRun
  let last := unaryLast.embed s.unarySlots bounded.work
  have lastParked : last.Parked := by
    refine ⟨unaryParked.1, fun i => ?_, unaryParked.2.2⟩
    by_cases used : i ∈ Set.range s.unarySlots
    · obtain ⟨j, rfl⟩ := used
      change Parked ((unaryLast.embed s.unarySlots _).work (s.unarySlots j))
      rw [MachineTapes.embed_at]
      exact unaryParked.2.1 j
    · change Parked ((unaryLast.embed s.unarySlots _).work i)
      rw [MachineTapes.embed_outside _ _ _ used]
      exact boundParked.2.1 i
  have endpoint : last = (s.controller.boundary raw word cap).embed s.activeSlots last.work := by
    refine MachineTapes.ext_work ?_ ?_ ?_
    · exact unaryInput.trans newInput
    · intro slot
      by_cases used : slot ∈ Set.range s.activeSlots
      · obtain ⟨i, rfl⟩ := used
        rw [MachineTapes.embed_at]
        by_cases fuel : i = s.controller.capacitySlot
        · subst i
          change (unaryLast.embed s.unarySlots _).work (s.unarySlots 1) =
            (s.controller.boundary raw word cap).work s.controller.capacitySlot
          rw [MachineTapes.embed_at, unaryCounter]
          unfold capCode
          rw [readoutResetCapacityCode_exact]
          simp [IndexedReadoutMachines.boundary, s.controller.state_ne_capacity.symm, cap]
        · have outside : s.activeSlots i ∉ Set.range s.unarySlots := by
            intro h
            obtain equals | equals := s.unary_used h
            · have numerals := (s.active_bounds i).2
              rw [equals, capacityCode_val] at numerals
              omega
            · exact fuel (s.activeSlots.injective equals)
          change (unaryLast.embed s.unarySlots _).work (s.activeSlots i) = _
          rw [MachineTapes.embed_outside _ _ _ outside, preserveActive]
          by_cases stat : i = s.controller.stateSlot
          · subst i
            exact startStored.trans (s.controller.boundary_state raw word cap).symm
          · exact (activeKeep i stat).trans
              (s.controller.boundary_other raw word cap i stat fuel).symm
      · exact (MachineTapes.embed_outside _ _ _ used).symm
    · exact unaryOutput
  have combined := (oneRun.mono (by omega : peak ≤ 3 * peak + 5)).seq_parked (by omega)
    (originMarkers.cfg _) bootedParked (frameRun.seq_parked (by omega) (bootedMarkers.cfg _)
      frameParked (codeRun.seq_parked (by omega) (frameMarkers.cfg _) boundParked
        (finalRun.mono (by omega))))
  exact ⟨last, combined, lastParked, finalRun.markers boundMarkers, endpoint⟩

end ReadoutSetup

end RelativizedClasses
