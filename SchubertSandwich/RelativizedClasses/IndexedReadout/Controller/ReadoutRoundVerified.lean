import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutQueryStage
import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutCleanupCycle
import Mathlib.Tactic.Linarith

/-! # One complete indexed-readout workspace round -/

namespace RelativizedClasses

open Complexity Complexity.TM

namespace IndexedReadoutMachines

/-- The ordinary phase budgets fit under the round space needed for register cleanup. -/
theorem roundSpace_contains (m : IndexedReadoutMachines) (capacity : ℕ) :
    3 * capacity + 5 ≤ m.roundSpace capacity := by
  unfold roundSpace
  nlinarith

/-- Run one circuit readout step and restore the same layout for the successor word. -/
theorem round_run (m : IndexedReadoutMachines) (input live answer : List Bool)
    (capacity : ℕ) (positive : 3 ≤ capacity)
    (desc : m.descriptor.qstart ≠ m.descriptor.qhalt)
    (reply : (readoutAction (live.drop 1)).AnsweredWithin m.descriptor input capacity answer)
    (liveFit : live.length ≤ capacity) (answerFit : answer.length + 1 ≤ capacity)
    (gateTime : 1 + m.tag.timeBound.eval live.length ≤ capacity)
    (addressTime : 1 + m.payload.timeBound.eval live.length ≤ capacity)
    (packetFit : (packedReadoutPayload live).length + 1 ≤ capacity)
    (pairFit : pairInputWorkTime live answer + 1 ≤ capacity)
    (updateTime : 1 + m.update.timeBound.eval (pair live answer).length ≤ capacity)
    (nextFit : (packedReadoutNext (pair live answer)).length + 1 ≤ capacity) :
    WorkspaceBetween m.round (m.boundary input live capacity)
      (m.boundary input (packedReadoutNext (pair live answer)) capacity)
      input.length (m.roundSpace capacity) := by
  let nextWord := packedReadoutNext (pair live answer)
  have pos : 1 ≤ capacity := by omega
  have moderate := m.roundSpace_contains capacity
  have large : 1 ≤ m.roundSpace capacity := by omega
  obtain ⟨tagged, addressed, queried, tagRun, addressRun, replyRun, taggedParked, taggedMarkers,
    addrParked, addrMarkers, queryParked, queryMarkers, queryFit, inputEq, outputEq, liveStored,
    windowStored, result, free⟩ :=
    m.queryStage_run input live answer capacity positive desc reply liveFit gateTime addressTime
      packetFit
  have realBound : queried.input.head ≤ input.length + 1 := by
    rw [inputEq]
    change 1 ≤ _
    omega
  have outputOne : queried.output.head = 1 := by rw [outputEq]; rfl
  let sourceReady := queried.rewindAt m.replySlot
  have rewindReply := rewindWorkTM_between m.replySlot queried input.length capacity queryParked
    (queryMarkers.2.1 m.replySlot)
    (MachineTapes.within _ queryFit realBound outputOne)
  have readyParked := queryParked.rewindAt m.replySlot
  have readyMarkers := queryMarkers.rewindAt m.replySlot
  have readyFit := queryFit.rewindAt m.replySlot pos
  have stored : (sourceReady.work m.replySlot).HasOutput answer := by
    change ((queried.setWork m.replySlot ⟨1, (queried.work m.replySlot).cells⟩).work
      m.replySlot).HasOutput answer
    rw [MachineTapes.setWork_at]
    exact result
  have readyHead : (sourceReady.work m.replySlot).head = 1 := by
    change ((queried.setWork m.replySlot ⟨1, (queried.work m.replySlot).cells⟩).work
      m.replySlot).head = 1
    rw [MachineTapes.setWork_at]
  have different (i : Fin m.count) (value : i.val ≠ 4) : i ≠ m.replySlot :=
    fun h => value (by simpa using congrArg (fun slot : Fin m.count => slot.val) h)
  have readyCopy : sourceReady.work m.savedReplySlot = parkedBlank := by
    exact (MachineTapes.setWork_elsewhere queried (different m.savedReplySlot (by simp)) _).trans
      (free _ (by simp))
  have copyReply := copyToVirtualInputTM_between
    (different m.savedReplySlot (by simp)).symm sourceReady answer input.length capacity
    readyParked readyHead stored readyCopy (MachineTapes.within _ readyFit realBound outputOne)
  let copied := (sourceReady.setWork m.savedReplySlot (registerWord answer)).setWork m.replySlot
    ⟨answer.length + 1, (sourceReady.work m.replySlot).cells⟩
  have copiedParked : copied.Parked :=
    (sourceReady.setWork m.savedReplySlot (registerWord answer)).setWork_parked
      (sourceReady.setWork_parked readyParked (registerWord_parked answer))
      ⟨by change 1 ≤ answer.length + 1; omega, (readyParked.2.1 m.replySlot).2⟩
  have copiedMarkers : copied.Markers :=
    (readyMarkers.setWork m.savedReplySlot _ (registerWord_invariant _)).setWork m.replySlot
      _ (readyMarkers.2.1 m.replySlot)
  have copiedFit : copied.RegistersFit capacity :=
    (readyFit.setWork m.savedReplySlot _ pos
      (fun j h => registerWord_blank_after j (by omega))).setWork m.replySlot _
        answerFit (readyFit m.replySlot).2
  have copyKeeps (i : Fin m.count) (notSource : i.val ≠ 4) (notDest : i.val ≠ 5) :
      copied.work i = queried.work i := by
    have ns := different i notSource
    have nd : i ≠ m.savedReplySlot := fun h => notDest
      (by simpa using congrArg (fun slot : Fin m.count => slot.val) h)
    change ((sourceReady.setWork m.savedReplySlot (registerWord answer)).setWork m.replySlot
      ⟨answer.length + 1, (sourceReady.work m.replySlot).cells⟩).work i = _
    rw [MachineTapes.setWork_elsewhere _ ns _, MachineTapes.setWork_elsewhere _ nd _]
    exact MachineTapes.setWork_elsewhere queried ns _
  have stateBeforePair : copied.work (m.pairSlots 0) = registerWord live := by
    change copied.work m.stateSlot = _
    exact (copyKeeps _ (by simp) (by simp)).trans liveStored
  have answerBeforePair : copied.work (m.pairSlots 1) = registerWord answer := by
    change ((sourceReady.setWork m.savedReplySlot (registerWord answer)).setWork m.replySlot
      ⟨answer.length + 1, (sourceReady.work m.replySlot).cells⟩).work m.savedReplySlot = _
    rw [MachineTapes.setWork_elsewhere _ (different _ (by simp)) _, MachineTapes.setWork_at]
  have destBeforePair : copied.work (m.pairSlots 2) = parkedBlank := by
    change copied.work m.pairSlot = parkedBlank
    exact (copyKeeps _ (by simp) (by simp)).trans (free _ (by simp))
  obtain ⟨paired, pairRun, pairedParked, pairedMarkers, pairedFit, pairedInput, pairedOutput,
    packetStored, keepsPair⟩ :=
    pairParkedRegisters_run m.pairSlots copied live answer input.length capacity copiedParked
      copiedMarkers copiedFit realBound outputEq stateBeforePair answerBeforePair destBeforePair
      pairFit
  have updateReady := ready_applyPre m.update.machine m.updateSlots paired (pair live answer) (by
    rw [updateSlots_source]
    exact packetStored) (by
      intro i used except
      have range := m.updateSlots_range used
      rw [updateSlots_source] at except
      have notPair : i.val ≠ 6 := fun h => except (Fin.ext h)
      have outside : i ∉ Set.range m.pairSlots := by
        intro overlap
        have := m.pairSlots_range overlap
        omega
      rw [keepsPair i outside, copyKeeps i (by omega) (by omega)]
      exact free _ (by omega))
  have nextBlank : paired.work m.nextSlot = parkedBlank := by
    have notPair : m.nextSlot ∉ Set.range m.pairSlots := by
      intro h
      have := m.pairSlots_range h
      simp at this
    rw [keepsPair _ notPair, copyKeeps _ (by simp) (by simp)]
    exact free _ (by simp)
  have updateOutside : m.nextSlot ∉ Set.range m.updateSlots := by
    intro h
    have := m.updateSlots_range h
    simp at this
    omega
  have pairedInputBound : paired.input.head ≤ input.length + 1 := by rwa [pairedInput]
  have pairWordFit : (pair live answer).length ≤ capacity := by
    unfold pairInputWorkTime at pairFit
    simp only [pair_length]
    omega
  obtain ⟨computed, updateRun, finalParked, finalMarkers, finalFit, finalInput, finalOutput,
    _, savedNext, keepsUpdate⟩ :=
    transformRegister_run m.update m.updateSlots m.nextSlot updateOutside paired input.length
      capacity (pair live answer) pairedParked pairedMarkers pairedFit pairedInputBound pairedOutput
      nextBlank updateReady pairWordFit updateTime nextFit
  have finalWindow : computed.work m.capacitySlot = regTape capacity := by
    have offUpdate : m.capacitySlot ∉ Set.range m.updateSlots := by
      intro h
      have := m.updateSlots_range h
      simp at this
      omega
    have offPair : m.capacitySlot ∉ Set.range m.pairSlots := by
      intro h
      have := m.pairSlots_range h
      simp at this
    rw [keepsUpdate _ offUpdate m.capacity_ne_next, keepsPair _ offPair,
      copyKeeps _ (by simp) (by simp)]
    exact windowStored
  have reset := m.cleanupMachine_run computed input nextWord capacity pos
    finalParked finalMarkers finalFit (finalInput.trans (pairedInput.trans inputEq))
    finalOutput finalWindow savedNext nextFit
  unfold round cleanupMachine at *
  exact (tagRun.mono moderate).seq_parked large ((m.boundary_markers input live capacity).cfg _)
    taggedParked ((addressRun.mono moderate).seq_parked large (taggedMarkers.cfg _)
      addrParked ((replyRun.mono (by omega)).seq_parked large (addrMarkers.cfg _)
        queryParked ((rewindReply.mono (by omega)).seq_parked large (queryMarkers.cfg _)
          readyParked ((copyReply.mono (by omega)).seq_parked large (readyMarkers.cfg _)
            copiedParked ((pairRun.mono (by omega)).seq_parked large (copiedMarkers.cfg _)
              pairedParked ((updateRun.mono moderate).seq_parked large (pairedMarkers.cfg _)
                finalParked reset))))))

end IndexedReadoutMachines

end RelativizedClasses
