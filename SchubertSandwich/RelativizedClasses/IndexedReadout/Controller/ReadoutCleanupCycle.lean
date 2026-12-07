import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutRoundBoundary
import Mathlib.Tactic.Linarith

/-! # Reusing the same scratch block on the next readout round -/

namespace RelativizedClasses

open Complexity Complexity.TM

namespace IndexedReadoutMachines

/-- The peak of one round, including the bounded reset trips. -/
def roundSpace (m : IndexedReadoutMachines) (capacity : ℕ) : ℕ :=
  (5 * m.count + 40) * (capacity + 5)

/-- Reset all used tapes, move the next state, and reset the scratch source too. -/
def cleanupMachine (m : IndexedReadoutMachines) : TM m.count :=
  seqTM (resetTapesTM m.cleanupTargets m.capacitySlot)
    (seqTM (copyToVirtualInputTM m.nextSlot m.stateSlot)
      (resetTapesTM [m.nextSlot] m.capacitySlot))

private theorem clearly_different {m : IndexedReadoutMachines} {a b : Fin m.count}
    (different : a.val ≠ b.val) : a ≠ b :=
  fun e => different (congrArg (fun slot : Fin m.count => slot.val) e)

/-- The state and capacity registers are distinct. -/
theorem state_ne_capacity (m : IndexedReadoutMachines) : m.stateSlot ≠ m.capacitySlot :=
  clearly_different (by decide : (0 : ℕ) ≠ 1)

/-- The current and next state registers are distinct. -/
theorem state_ne_next (m : IndexedReadoutMachines) : m.stateSlot ≠ m.nextSlot :=
  clearly_different (by decide : (0 : ℕ) ≠ 7)

/-- The capacity and successor-state registers are distinct. -/
theorem capacity_ne_next (m : IndexedReadoutMachines) : m.capacitySlot ≠ m.nextSlot :=
  clearly_different (by decide : (1 : ℕ) ≠ 7)

private theorem resetBudget_le (m : IndexedReadoutMachines) (capacity length : ℕ)
    (lengthFit : length ≤ m.count) :
    capacity + (length * (capacity + 4) + capacity * 4 + 8 + 1 +
      (length * (capacity + 4) + 1)) ≤ m.roundSpace capacity := by
  have mul := Nat.mul_le_mul_right (capacity + 4) lengthFit
  unfold roundSpace
  nlinarith

/-- All dirty scratch is cleared, and one new compact state is put at the loop checkpoint. -/
theorem cleanupMachine_run (m : IndexedReadoutMachines) (first : MachineTapes m.count)
    (raw next : List Bool) (capacity : ℕ) (positive : 1 ≤ capacity)
    (parked : first.Parked) (markers : first.Markers) (fits : first.RegistersFit capacity)
    (input : first.input = registerWord raw) (output : first.output = parkedBlank)
    (capacityWord : first.work m.capacitySlot = regTape capacity)
    (nextWord : first.work m.nextSlot = registerWord next) (nextFits : next.length + 1 ≤ capacity) :
    WorkspaceBetween m.cleanupMachine first (m.boundary raw next capacity) raw.length
      (m.roundSpace capacity) := by
  let wiped : MachineTapes m.count :=
    { first with work := fun i => if i ∈ m.cleanupTargets then parkedBlank else first.work i }
  have capacityRetained : m.capacitySlot ∉ m.cleanupTargets := by simp
  have nextRetained : m.nextSlot ∉ m.cleanupTargets := by simp
  have stateClean : m.stateSlot ∈ m.cleanupTargets := by
    simp [state_ne_capacity, state_ne_next]
  have inputFits : first.input.head ≤ raw.length + 1 := by
    rw [input]
    change 1 ≤ _
    omega
  have outputOne : first.output.head = 1 := by rw [output]; rfl
  have reset := resetTapesTM_between first m.cleanupTargets m.cleanupTargets_nodup m.capacitySlot
    capacityRetained raw.length capacity markers.1 parked.1 output capacityWord
    (fun i _ => markers.2.1 i) (fun i _ _ => parked.2.1 i) (fun i _ => fits i)
    (MachineTapes.within _ fits inputFits outputOne)
  have wipedParked : wiped.Parked := by
    refine ⟨parked.1, fun i => ?_, parked.2.2⟩
    change Parked (if i ∈ m.cleanupTargets then parkedBlank else first.work i)
    split
    · exact registerWord_parked []
    · exact parked.2.1 i
  have wipedMarkers : wiped.Markers := by
    refine ⟨markers.1, fun i => ?_, markers.2.2⟩
    change Tape.StartInvariant (if i ∈ m.cleanupTargets then parkedBlank else first.work i)
    split
    · exact registerWord_invariant []
    · exact markers.2.1 i
  have wipedFit : wiped.RegistersFit capacity := by
    intro i
    change (if i ∈ m.cleanupTargets then parkedBlank else first.work i).head ≤ capacity ∧
      ∀ j, capacity < j → (if i ∈ m.cleanupTargets then parkedBlank else first.work i).cells j =
        Γ.blank
    split
    · exact ⟨positive, fun j beyond => registerWord_blank_after (word := []) j (by simp; omega)⟩
    · exact fits i
  have wipedNext : wiped.work m.nextSlot = registerWord next := by
    change (if m.nextSlot ∈ m.cleanupTargets then parkedBlank else first.work m.nextSlot) = _
    rwa [ite_eq_right nextRetained]
  have wipedState : wiped.work m.stateSlot = parkedBlank := by
    change (if m.stateSlot ∈ m.cleanupTargets then parkedBlank else first.work m.stateSlot) = _
    rw [ite_eq_left stateClean]
  have wipedCapacity : wiped.work m.capacitySlot = regTape capacity := by
    change (if m.capacitySlot ∈ m.cleanupTargets then parkedBlank
      else first.work m.capacitySlot) = _
    rwa [ite_eq_right capacityRetained]
  have copy := copyToVirtualInputTM_between (m.state_ne_next.symm) wiped next raw.length capacity
    wipedParked (by rw [wipedNext]; rfl) (wipedNext ▸ registerWord_output next)
    wipedState (MachineTapes.within _ wipedFit inputFits outputOne)
  let copied := (wiped.setWork m.stateSlot (registerWord next)).setWork m.nextSlot
    ⟨next.length + 1, (wiped.work m.nextSlot).cells⟩
  have copiedParked : copied.Parked :=
    (wiped.setWork m.stateSlot (registerWord next)).setWork_parked
      (wiped.setWork_parked wipedParked (registerWord_parked next))
      ⟨by change 1 ≤ next.length + 1; omega, (wipedParked.2.1 m.nextSlot).2⟩
  have copiedMarkers : copied.Markers :=
    (wipedMarkers.setWork m.stateSlot _ (registerWord_invariant next)).setWork m.nextSlot _
      (wipedMarkers.2.1 m.nextSlot)
  have copiedFit : copied.RegistersFit capacity :=
    (wipedFit.setWork m.stateSlot _ positive
      (fun j beyond => registerWord_blank_after j (by omega))).setWork m.nextSlot _
        nextFits (wipedFit m.nextSlot).2
  have copiedCapacity : copied.work m.capacitySlot = regTape capacity := by
    change ((wiped.setWork m.stateSlot (registerWord next)).setWork m.nextSlot _).work _ = _
    rw [MachineTapes.setWork_elsewhere _ m.capacity_ne_next _,
      MachineTapes.setWork_elsewhere _ m.state_ne_capacity.symm _]
    exact wipedCapacity
  have lastReset := resetTapesTM_between copied [m.nextSlot] (List.nodup_singleton _)
    m.capacitySlot (by simpa using m.capacity_ne_next) raw.length capacity copiedMarkers.1
    copiedParked.1 output copiedCapacity (fun i _ => copiedMarkers.2.1 i)
    (fun i _ _ => copiedParked.2.1 i) (fun i _ => copiedFit i)
    (MachineTapes.within _ copiedFit inputFits outputOne)
  let done : MachineTapes m.count :=
     { copied with work := fun i => if i ∈ [m.nextSlot] then parkedBlank else copied.work i }
  have final : done = m.boundary raw next capacity := by
    refine MachineTapes.ext_work input ?_ output
    intro i
    by_cases nextTape : i = m.nextSlot
    · subst i
      change (if m.nextSlot ∈ [m.nextSlot] then parkedBlank else copied.work m.nextSlot) = _
      rw [ite_eq_left (List.mem_singleton_self _)]
      exact (m.boundary_other raw next capacity m.nextSlot m.state_ne_next.symm
        m.capacity_ne_next.symm).symm
    · change (if i ∈ [m.nextSlot] then parkedBlank else copied.work i) = _
      rw [ite_eq_right (by simpa using nextTape)]
      change ((wiped.setWork m.stateSlot (registerWord next)).setWork m.nextSlot _).work i = _
      rw [MachineTapes.setWork_elsewhere _ nextTape _]
      by_cases stateTape : i = m.stateSlot
      · subst i
        rw [MachineTapes.setWork_at, boundary_state]
      · rw [MachineTapes.setWork_elsewhere _ stateTape _]
        change (if i ∈ m.cleanupTargets then parkedBlank else first.work i) = _
        by_cases capTape : i = m.capacitySlot
        · subst i
          rw [ite_eq_right capacityRetained, capacityWord]
          simp [boundary, m.state_ne_capacity.symm]
        · rw [ite_eq_left (cleanupTargets_mem.mpr ⟨capTape, nextTape⟩)]
          exact (m.boundary_other raw next capacity i stateTape capTape).symm
  change WorkspaceBetween _ copied done _ _ at lastReset
  rw [final] at lastReset
  have large : 1 ≤ m.roundSpace capacity := by
    have positive : 0 < m.roundSpace capacity := by unfold roundSpace; positivity
    exact positive
  have largeCopy : capacity + (2 * next.length + 5) ≤ m.roundSpace capacity := by
    unfold roundSpace
    nlinarith
  have countNonzero : 1 ≤ m.count := by unfold count; omega
  exact (reset.mono (m.resetBudget_le capacity _ m.cleanupTargets_length_le)).seq_parked large
    (markers.cfg _) wipedParked ((copy.mono largeCopy).seq_parked large
      (wipedMarkers.cfg _) copiedParked (lastReset.mono (m.resetBudget_le capacity _ (by
        simpa only [List.length_singleton] using countNonzero))))

end IndexedReadoutMachines

end RelativizedClasses
