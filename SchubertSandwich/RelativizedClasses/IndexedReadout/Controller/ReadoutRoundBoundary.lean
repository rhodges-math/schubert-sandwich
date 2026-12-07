import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutRoundMachine
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RunRegisterBounds
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.UnaryRegisterPreparation

/-! # Selector positions and clean entry registers for the readout controller -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- The work-to-work entry leaves every slot other than its virtual input blank. -/
theorem applyPre_other {k : ℕ} (machine : TM k) (packet : List Bool) (input : Tape)
    (i : Fin (k + 2)) (other : i ≠ callbackInputTape k) :
    machine.applyPre packet input i = parkedBlank := by
  revert other
  refine Fin.lastCases ?_ ?_ i
  · intro _
    rw [TM.applyPre, Fin.snoc_last]
  · intro j other
    by_cases before : j.val < k
    · rw [TM.applyPre, Fin.snoc_castSucc]
      simp only [TM.retargetInputStartedCfg, before, ite_true, parkedBlank]
    · have last : j = Fin.last k := by
        apply Fin.ext
        have bound := j.isLt
        simp only [Fin.val_last]
        omega
      subst j
      exact False.elim (other rfl)

/-- The apply precondition locates the callback word on its designated tape. -/
theorem applyPre_callbackInput {k : ℕ} (machine : TM k) (packet : List Bool) (input : Tape) :
    machine.applyPre packet input (callbackInputTape k) = registerWord packet := by
  unfold callbackInputTape TM.applyPre
  rw [Fin.snoc_castSucc]
  simp only [TM.retargetInputStartedCfg, Fin.val_last, Nat.lt_irrefl, ite_false]
  rfl

/-- Parked register data fill the apply precondition for the callback. -/
theorem ready_applyPre {k n : ℕ} (machine : TM k) (slots : Fin (k + 2) ↪ Fin n)
    (tapes : MachineTapes n) (word : List Bool)
    (stored : tapes.work (slots (callbackInputTape k)) = registerWord word)
    (unused : ∀ i, i ∈ Set.range slots → i ≠ slots (callbackInputTape k) →
      tapes.work i = parkedBlank) :
    ∀ i, tapes.work (slots i) = machine.applyPre word tapes.input i := by
  intro i
  by_cases source : i = callbackInputTape k
  · subst i
    rw [applyPre_callbackInput]
    exact stored
  · rw [applyPre_other machine word tapes.input i source]
    exact unused _ (Set.mem_range_self i) (fun equal => source (slots.injective equal))

/-- The entering state register and the capacity are the only populated round registers. -/
def IndexedReadoutMachines.boundary (m : IndexedReadoutMachines) (input live : List Bool)
    (capacity : ℕ) : MachineTapes m.count :=
  ⟨registerWord input,
    fun i => if i = m.stateSlot then registerWord live
      else if i = m.capacitySlot then regTape capacity else parkedBlank,
    parkedBlank⟩

namespace IndexedReadoutMachines

/-- The state and scratch registers are parked at every round boundary. -/
theorem boundary_parked (m : IndexedReadoutMachines) (input live : List Bool) (capacity : ℕ) :
    (m.boundary input live capacity).Parked := by
  refine ⟨registerWord_parked _, fun i => ?_, registerWord_parked []⟩
  change Parked (if i = m.stateSlot then registerWord live
    else if i = m.capacitySlot then regTape capacity else parkedBlank)
  split
  · exact registerWord_parked _
  · split
    · exact parked_regTape _
    · exact registerWord_parked []

/-- All tapes have their start markers at a round boundary. -/
theorem boundary_markers (m : IndexedReadoutMachines) (input live : List Bool) (capacity : ℕ) :
    (m.boundary input live capacity).Markers := by
  refine ⟨registerWord_invariant _, fun i => ?_, registerWord_invariant []⟩
  change Tape.StartInvariant (if i = m.stateSlot then registerWord live
    else if i = m.capacitySlot then regTape capacity else parkedBlank)
  split
  · exact registerWord_invariant _
  · split
    · exact startInvariant_regTape _
    · exact registerWord_invariant []

/-- An in-budget state and reset word fit the round register bound. -/
theorem boundary_fits (m : IndexedReadoutMachines) (input live : List Bool) (capacity : ℕ)
    (pos : 1 ≤ capacity) (liveFits : live.length ≤ capacity) :
    (m.boundary input live capacity).RegistersFit capacity := by
  intro i
  change (if i = m.stateSlot then registerWord live
    else if i = m.capacitySlot then regTape capacity else parkedBlank).head ≤ capacity ∧
      ∀ j, capacity < j → (if i = m.stateSlot then registerWord live
        else if i = m.capacitySlot then regTape capacity else parkedBlank).cells j = Γ.blank
  by_cases state : i = m.stateSlot
  · rw [ite_eq_left state]
    exact ⟨pos, fun j beyond => registerWord_blank_after j (by omega)⟩
  · rw [ite_eq_right state]
    by_cases cap : i = m.capacitySlot
    · rw [ite_eq_left cap, ← registerWord_replicate_true]
      exact ⟨pos, fun j beyond => registerWord_blank_after j (by simpa)⟩
    · rw [ite_eq_right cap]
      exact ⟨pos, fun j beyond => registerWord_blank_after (word := []) j (by simp; omega)⟩

/-- The live state is in the designated boundary register. -/
@[simp] theorem boundary_state (m : IndexedReadoutMachines) (input live : List Bool)
    (capacity : ℕ) :
    (m.boundary input live capacity).work m.stateSlot = registerWord live := by
  simp [boundary]

/-- A scratch register outside the state and capacity slots is blank. -/
theorem boundary_other (m : IndexedReadoutMachines) (input live : List Bool) (capacity : ℕ)
    (i : Fin m.count) (notState : i ≠ m.stateSlot) (notWindow : i ≠ m.capacitySlot) :
    (m.boundary input live capacity).work i = parkedBlank := by
  simp [boundary, notState, notWindow]

/-- The cleanup list contains precisely the registers other than state and capacity. -/
@[simp] theorem cleanupTargets_mem {m : IndexedReadoutMachines} {i : Fin m.count} :
    i ∈ m.cleanupTargets ↔ i ≠ m.capacitySlot ∧ i ≠ m.nextSlot := by
  simp [cleanupTargets]

/-- Each cleanup register occurs once in the sweep. -/
theorem cleanupTargets_nodup (m : IndexedReadoutMachines) : m.cleanupTargets.Nodup :=
  (List.nodup_finRange _).filter _

/-- The cleanup sweep visits at most the number of work tapes. -/
theorem cleanupTargets_length_le (m : IndexedReadoutMachines) :
    m.cleanupTargets.length ≤ m.count := by
  have h := List.length_filter_le (l := List.finRange m.count)
    (p := fun i => decide (i ≠ m.capacitySlot ∧ i ≠ m.nextSlot))
  simpa [cleanupTargets] using h

end IndexedReadoutMachines

end RelativizedClasses
