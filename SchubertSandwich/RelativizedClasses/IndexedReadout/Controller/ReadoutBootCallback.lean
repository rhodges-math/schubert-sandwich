import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutBootRelay
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.EmbeddedTapeBoundaries
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RegisterTransducers
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RunRegisterBounds

/-! # A bounded setup callback on its own work-tape block -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- The slot carrying the short virtual input of an embedded callback. -/
def readoutCallRequest {k n : ℕ} (slots : Fin (k + 2) ↪ Fin n) : Fin n :=
  slots (callbackInputTape k)

/-- The scratch result slot of an embedded callback. -/
def readoutCallRaw {k n : ℕ} (slots : Fin (k + 2) ↪ Fin n) : Fin n :=
  slots (Fin.last (k + 1))

/-- Execute the callback, return its short input to cell one, and save its canonical answer. -/
noncomputable def readoutCallTM {k n : ℕ} (machine : TM k) (slots : Fin (k + 2) ↪ Fin n)
    (saved : Fin n) : TM n :=
  seqTM (embedWorkTM machine.applyTM slots)
    (readoutRelayTM (readoutCallRequest slots) (readoutCallRaw slots) saved)

/-- The virtual input has the short packet, and the remaining selected registers are blank. -/
theorem shortCallbackEntry_at {k : ℕ} (machine : TM k) (input : Tape) (packet : List Bool)
    (i : Fin (k + 2)) :
    (shortCallbackEntry machine input packet).work i =
      if i = callbackInputTape k then registerWord packet else parkedBlank := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have diff : Fin.last (k + 1) ≠ callbackInputTape k := by
      intro eq
      have h := congrArg Fin.val eq
      change k + 1 = k at h
      omega
    change machine.applyPre packet input (Fin.last (k + 1)) = _
    rw [ite_eq_right diff]
    exact (machine.applyPre_spec packet input).2
  · have val : Fin.castSucc j = callbackInputTape k ↔ j.val = k := by
      rw [Fin.ext_iff]
      rfl
    change machine.applyPre packet input (Fin.castSucc j) = _
    rw [TM.applyPre, Fin.snoc_castSucc]
    change (if j.val < k then parkedBlank else registerWord packet) =
      if Fin.castSucc j = callbackInputTape k then registerWord packet else parkedBlank
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with below | same
    · rw [ite_eq_left below, ite_eq_right (fun eq => (Nat.ne_of_lt below) (val.mp eq))]
    · rw [ite_eq_right (by omega), ite_eq_left (val.mpr same)]

/-- Previous work registers can sit outside the callback block and are retained verbatim. -/
theorem readoutCall_between {k n : ℕ} (machine : TM k) (slots : Fin (k + 2) ↪ Fin n)
    (saved : Fin n) (savedOutside : saved ∉ Set.range slots) (frame : Fin n → Tape)
    (frameParked : ∀ i, i ∉ Set.range slots → Parked (frame i))
    (frameMarkers : ∀ i, i ∉ Set.range slots → (frame i).StartInvariant)
    {packet answer : List Bool} {space : ℕ}
    (nonterminal : machine.qstart ≠ machine.qhalt)
    (writes : TranscribesWithin machine packet answer space)
    (input : Tape) (inputParked : Parked input) (inputMarker : input.StartInvariant)
    (inputLength B : ℕ) (inputFits : input.head ≤ inputLength + 1)
    (budget : packet.length + space + 2 ≤ B)
    (frameFits : ∀ i, i ∉ Set.range slots → (frame i).head ≤ B)
    (savedBlank : frame saved = parkedBlank) :
    let first := (shortCallbackEntry machine input packet).embed slots frame
    ∃ last, WorkspaceBetween (readoutCallTM machine slots saved) first last inputLength
        (3 * B + 2 * answer.length + 10) ∧
      last.input = input ∧ last.output = parkedBlank ∧ last.Parked ∧ last.Markers ∧
      last.work (readoutCallRequest slots) = registerWord packet ∧
      last.work saved = registerWord answer ∧
      (∀ i, i ∉ Set.range slots → i ≠ saved → last.work i = frame i) := by
  let virtual := readoutCallRequest slots
  let raw := readoutCallRaw slots
  let within := packet.length + space + 2
  let localFirst := shortCallbackEntry machine input packet
  let first := localFirst.embed slots frame
  have virtual_ne_raw : virtual ≠ raw := by
    intro eq
    have h := congrArg Fin.val (slots.injective eq)
    change k = k + 1 at h
    omega
  have saved_ne_virtual : saved ≠ virtual := fun eq =>
    savedOutside (eq ▸ Set.mem_range_self (callbackInputTape k))
  have saved_ne_raw : saved ≠ raw := fun eq =>
    savedOutside (eq ▸ Set.mem_range_self (Fin.last (k + 1)))
  have realHead : max input.head 1 ≤ inputLength + (packet.length + space + 1) + 1 :=
    max_le (by omega) (by omega)
  obtain ⟨safe, finish, duration, trace, halted, keepInput, keepOutput, result, _⟩ :=
    boundedApply_run machine nonterminal writes input inputParked inputMarker inputLength realHead
  let localDone : MachineTapes (k + 2) := ⟨finish.input, finish.work, finish.output⟩
  let after := localDone.embed slots frame
  have localMarker : localFirst.Markers :=
    ⟨inputMarker, applyPre_startInvariant machine packet input, startInvariant_initNil.move .right⟩
  have finish_eq : finish = localDone.atState machine.applyTM.qhalt :=
    Cfg.ext halted rfl rfl rfl
  have localRun : WorkspaceBetween machine.applyTM localFirst localDone inputLength within :=
    ⟨safe, duration, finish_eq ▸ trace⟩
  let call := embedWorkTM machine.applyTM slots
  have began : WorkspaceBetween call first after inputLength B :=
    (localRun.mono budget).embed slots frame frameParked frameFits
  have firstMarker : first.Markers := by
    refine ⟨inputMarker, fun i => ?_, startInvariant_initNil.move .right⟩
    by_cases hi : i ∈ Set.range slots
    · obtain ⟨j, rfl⟩ := hi
      rw [show first.work (slots j) = localFirst.work j from MachineTapes.embed_at _ _ _ _]
      exact localMarker.2.1 j
    · rw [show first.work i = frame i from MachineTapes.embed_outside _ _ _ hi]
      exact frameMarkers i hi
  have afterMarker := began.markers firstMarker
  let middle := after.advanceMarkers
  have middleMarker : middle.Markers := afterMarker.after_seam
  have parked : middle.Parked := afterMarker.parked_after_seam
  have middleInput : middle.input = input := by
    change transitionInput finish.input = input
    rw [keepInput, transitionInput_eq_self inputParked.read_ne_start]
  have middleOutput : middle.output = parkedBlank := by
    change transitionTape finish.output = _
    rw [keepOutput]
    exact transitionTape_eq_self (t := parkedBlank) parked_parkedBlank.read_ne_start
  have middleHeads (i : Fin n) : (middle.work i).head ≤ B := by
    obtain ⟨time, timed⟩ := began.2
    have head := (began.1 _ (TM.reaches_of_reachesIn timed)).1.1 i
    change (transitionTape (after.work i)).head ≤ B
    rw [transitionTape_of_startInvariant (afterMarker.2.1 i)]
    exact max_le head (by unfold within at *; omega)
  have middleCells (i : Fin n) : (middle.work i).cells = (after.work i).cells :=
    transitionTape_cells _ (afterMarker.2.1 i).2
  have middleSaved : middle.work saved = parkedBlank := by
    change transitionTape (after.work saved) = _
    rw [show after.work saved = frame saved from MachineTapes.embed_outside _ _ _ savedOutside,
      savedBlank]
    exact transitionTape_eq_self (t := parkedBlank) parked_parkedBlank.read_ne_start
  have middleHas : (middle.work raw).HasOutput answer := by
    have he : (after.work raw) = finish.work (Fin.last (k + 1)) :=
      MachineTapes.embed_at _ _ _ _
    refine (Tape.hasOutput_congr ((middleCells raw).trans (congrArg Tape.cells he)) answer).mpr
      result
  let last := readoutRelayExit middle virtual raw saved answer
  have relay := readoutRelay_between middle virtual raw saved virtual_ne_raw saved_ne_virtual
    saved_ne_raw inputLength B (by omega) parked.1 middleMarker.1
    (by rw [middleInput]; exact inputFits) middleMarker.2.1 middleHeads middleOutput middleSaved
    answer middleHas
  have joined := (began.mono (by omega : B ≤ 3 * B + 2 * answer.length + 10)).seq
    (by omega) (firstMarker.cfg _) relay.1
  refine ⟨last, joined, middleInput, rfl, relay.2, joined.markers firstMarker, ?_, ?_, ?_⟩
  · have headCells :
        (middle.work virtual).cells = (registerWord packet).cells := by
      apply (middleCells virtual).trans
      rw [show after.work virtual = finish.work (callbackInputTape k) from
        MachineTapes.embed_at _ _ _ _]
      exact (callbackInput_cells (localMarker.cfg _) (TM.reaches_of_reachesIn trace)).trans
        (congrArg Tape.cells (show localFirst.work (callbackInputTape k) = registerWord packet from
          (shortCallbackEntry_at machine input packet _).trans (ite_eq_left rfl)))
    dsimp only [last, readoutRelayExit]
    rw [MachineTapes.setWork_elsewhere _ virtual_ne_raw _, MachineTapes.setWork_elsewhere _
      saved_ne_virtual.symm _]
    change (if virtual ∈ [virtual, raw] then ⟨1, (middle.work virtual).cells⟩
      else parkTape (middle.work virtual)) = _
    rw [ite_eq_left (by simp)]
    exact Tape.ext rfl headCells
  · dsimp only [last, readoutRelayExit]
    rw [MachineTapes.setWork_elsewhere _ saved_ne_raw _, MachineTapes.setWork_at]
  · intro i outside other
    have neRaw : i ≠ raw := fun eq => outside (eq ▸ Set.mem_range_self (Fin.last (k + 1)))
    have neInput : i ≠ virtual := fun eq => outside (eq ▸ Set.mem_range_self (callbackInputTape k))
    have remains : middle.work i = frame i := by
      change transitionTape (after.work i) = _
      rw [show after.work i = frame i from MachineTapes.embed_outside _ _ _ outside,
        transitionTape_eq_self (frameParked i outside).read_ne_start]
    dsimp only [last, readoutRelayExit]
    rw [MachineTapes.setWork_elsewhere _ neRaw _, MachineTapes.setWork_elsewhere _ other _]
    change (if i ∈ [virtual, raw] then ⟨1, (middle.work i).cells⟩
      else parkTape (middle.work i)) = _
    rw [ite_eq_right (by simp [neInput, neRaw]), remains,
      parkTape_eq_self (frameParked i outside).1]

end RelativizedClasses
