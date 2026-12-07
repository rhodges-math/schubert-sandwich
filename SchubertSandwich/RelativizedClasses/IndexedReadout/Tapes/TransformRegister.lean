import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RegisterTransducers
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.EmbeddedTapeBoundaries
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RegisterDiscipline

/-! # A register transform with the source restored and the destination parked -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- A scratch result is normalized by copying its advertised output to a fresh register. -/
noncomputable def transformRegisterTM {n : ℕ} {f : List Bool → List Bool}
    (op : RegisterTransform f) (slots : Fin (op.workCount + 2) ↪ Fin n) (destination : Fin n) :
    TM n :=
  let src := slots (callbackInputTape op.workCount)
  let raw := slots (Fin.last (op.workCount + 1))
  seqTM (embedWorkTM op.machine.applyTM slots)
    (seqTM (rewindWorkTM src)
      (seqTM (rewindWorkTM raw) (copyToVirtualInputTM raw destination)))

/-- Normalize a polynomial-time callback's result without consuming its source register. -/
theorem transformRegister_run {n : ℕ} {f : List Bool → List Bool}
    (op : RegisterTransform f) (slots : Fin (op.workCount + 2) ↪ Fin n) (destination : Fin n)
    (destOutside : destination ∉ Set.range slots) (first : MachineTapes n)
    (inputLength capacity : ℕ) (word : List Bool)
    (inputParked : first.Parked) (markers : first.Markers) (fit : first.RegistersFit capacity)
    (inputBound : first.input.head ≤ inputLength + 1) (out : first.output = parkedBlank)
    (available : first.work destination = parkedBlank)
    (ready : ∀ i, first.work (slots i) = op.machine.applyPre word first.input i)
    (wordFit : word.length ≤ capacity) (timeFit : 1 + op.timeBound.eval word.length ≤ capacity)
    (resultFit : (f word).length + 1 ≤ capacity) :
    let source := slots (callbackInputTape op.workCount)
    ∃ last, WorkspaceBetween (transformRegisterTM op slots destination) first last inputLength
        (3 * capacity + 5) ∧
      last.Parked ∧ last.Markers ∧ last.RegistersFit capacity ∧
      last.input = first.input ∧ last.output = parkedBlank ∧
      last.work source = registerWord word ∧ last.work destination = registerWord (f word) ∧
      ∀ i, i ∉ Set.range slots → i ≠ destination → last.work i = first.work i := by
  let source := slots (callbackInputTape op.workCount)
  let raw := slots (Fin.last (op.workCount + 1))
  have rawNe : raw ≠ source := by
    intro eq
    have coord := congrArg Fin.val (slots.injective eq)
    simp [callbackInputTape] at coord
  have destNe : raw ≠ destination :=
    fun h => destOutside (h ▸ Set.mem_range_self (Fin.last (op.workCount + 1)))
  have srcNe : source ≠ destination :=
    fun h => destOutside (h ▸ Set.mem_range_self (callbackInputTape op.workCount))
  have capacityPositive : 1 ≤ capacity := by omega
  obtain ⟨localLast, localRun, inputSame, outputSame, value, sourceCells, localFit⟩ :=
    op.run word first.input inputParked.1 markers.1 inputLength inputBound capacity wordFit timeFit
  let middle := localLast.embed slots first.work
  have inMiddle : middle.input = first.input := inputSame
  have outMiddle : middle.output = parkedBlank := outputSame
  have middleKeep (i : Fin n) (outside : i ∉ Set.range slots) : middle.work i = first.work i :=
    localLast.embed_outside slots first.work outside
  have middleFit : middle.RegistersFit capacity := by
    intro i
    by_cases inside : i ∈ Set.range slots
    · obtain ⟨j, rfl⟩ := inside
      change ((localLast.embed slots first.work).work (slots j)).head ≤ _ ∧ _
      rw [MachineTapes.embed_at]
      exact (localFit j).2
    · rw [middleKeep i inside]
      exact fit i
  have middleMarkers : middle.Markers := by
    refine ⟨by rw [inMiddle]; exact markers.1, fun i => ?_,
      by rw [outMiddle]; exact startInvariant_initNil.move .right⟩
    by_cases inside : i ∈ Set.range slots
    · obtain ⟨j, rfl⟩ := inside
      exact (localLast.embed_at slots first.work j).symm ▸ (localFit j).1
    · rw [middleKeep i inside]
      exact markers.2.1 i
  have firstSame : (shortCallbackEntry op.machine first.input word).embed slots first.work =
      first := by
    refine MachineTapes.ext_work ?_ ?_ ?_
    · rfl
    · intro i
      by_cases inside : i ∈ Set.range slots
      · obtain ⟨j, rfl⟩ := inside
        rw [MachineTapes.embed_at]
        exact (ready j).symm
      · exact MachineTapes.embed_outside _ _ _ inside
    · exact out.symm
  have firstRun := localRun.embed slots first.work (fun i _ => inputParked.2.1 i)
    (fun i _ => (fit i).1)
  rw [firstSame] at firstRun
  let moved := middle.advanceMarkers
  let restored := moved.rewindAt source
  let rawParked := restored.rewindAt raw
  have movedParked := middleMarkers.parked_after_seam
  have movedMarkers := middleMarkers.after_seam
  have movedFit := middleFit.after_seam capacityPositive middleMarkers
  have inMoved : moved.input = first.input := by
    change transitionInput middle.input = _
    rw [inMiddle, transitionInput_eq_self inputParked.1.read_ne_start]
  have outMoved : moved.output = parkedBlank := by
    change transitionTape middle.output = _
    rw [outMiddle]
    exact transitionTape_eq_self (t := parkedBlank) parked_parkedBlank.read_ne_start
  have movedKeep (i : Fin n) (outside : i ∉ Set.range slots) : moved.work i = first.work i := by
    change transitionTape (middle.work i) = _
    rw [middleKeep i outside, transitionTape_eq_self (inputParked.2.1 i).read_ne_start]
  have inputFit : moved.input.head ≤ inputLength + 1 := by rwa [inMoved]
  have outputOne : moved.output.head = 1 := by rw [outMoved]; rfl
  have rewindSource := rewindWorkTM_between source moved inputLength capacity movedParked
    (movedMarkers.2.1 source) (moved.within _ movedFit inputFit outputOne)
  have restoredPark := movedParked.rewindAt source
  have restoredMarkers := movedMarkers.rewindAt source
  have restoredFit := movedFit.rewindAt source capacityPositive
  have rewindRaw := rewindWorkTM_between raw restored inputLength capacity restoredPark
    (restoredMarkers.2.1 raw) (restored.within _ restoredFit inputFit outputOne)
  have parked := restoredPark.rewindAt raw
  have allFit := restoredFit.rewindAt raw capacityPositive
  have allMarkers := restoredMarkers.rewindAt raw
  have sourceWord : restored.work source = registerWord word := by
    apply MachineTapes.rewindAt_eq_registerWord
    change (transitionTape (middle.work source)).cells = _
    rw [transitionTape_cells _ (middleMarkers.2.1 source).2]
    exact (localLast.embed_at slots first.work (callbackInputTape op.workCount)).symm ▸ sourceCells
  have rawWord : (rawParked.work raw).HasOutput (f word) := by
    rw [show rawParked.work raw = ⟨1, (restored.work raw).cells⟩ from
      MachineTapes.setWork_at _ _ _]
    have prev : restored.work raw = moved.work raw :=
      MachineTapes.setWork_elsewhere _ rawNe _
    rw [prev]
    change (transitionTape (middle.work raw)).HasOutput _
    apply (Tape.hasOutput_congr (transitionTape_cells _ (middleMarkers.2.1 raw).2) _).mpr
    exact (localLast.embed_at slots first.work (Fin.last (op.workCount + 1))).symm ▸ value
  have destReady : rawParked.work destination = parkedBlank := by
    rw [show rawParked.work destination = restored.work destination from
        MachineTapes.setWork_elsewhere _ destNe.symm _,
      show restored.work destination = moved.work destination from
        MachineTapes.setWork_elsewhere _ srcNe.symm _, movedKeep destination destOutside]
    exact available
  have copy := copyToVirtualInputTM_between destNe rawParked (f word) inputLength capacity
    parked (by rw [show rawParked.work raw = _ from MachineTapes.setWork_at _ _ _])
    rawWord destReady (rawParked.within _ allFit inputFit outputOne)
  let last := (rawParked.setWork destination (registerWord (f word))).setWork raw
    ⟨(f word).length + 1, (rawParked.work raw).cells⟩
  have budget : capacity + (2 * (f word).length + 5) ≤ 3 * capacity + 5 := by omega
  have combined := (firstRun.mono (by omega : capacity ≤ 3 * capacity + 5)).seq
    (by omega) (markers.cfg _) ((rewindSource.mono (by omega)).seq_parked (by omega)
      (movedMarkers.cfg _) restoredPark ((rewindRaw.mono (by omega)).seq_parked (by omega)
        (restoredMarkers.cfg _) parked (copy.mono budget)))
  refine ⟨last, combined, ?_, ?_, ?_, inMoved, outMoved, ?_, ?_, ?_⟩
  · exact (rawParked.setWork destination (registerWord (f word))).setWork_parked
      (rawParked.setWork_parked parked (registerWord_parked _))
      ⟨by change 1 ≤ (f word).length + 1; omega, (parked.2.1 raw).2⟩
  · exact (allMarkers.setWork destination _ (registerWord_invariant _)).setWork raw _
      (allMarkers.2.1 raw)
  · exact (allFit.setWork destination _ capacityPositive
      (fun j h => registerWord_blank_after j (by omega))).setWork raw _ resultFit (allFit raw).2
  · rw [MachineTapes.setWork_elsewhere _ rawNe.symm _, MachineTapes.setWork_elsewhere _ srcNe _]
    exact (MachineTapes.setWork_elsewhere restored rawNe.symm _).trans sourceWord
  · rw [MachineTapes.setWork_elsewhere _ destNe.symm _, MachineTapes.setWork_at]
  · intro i outside retained
    have hraw : i ≠ raw := fun eq => outside (eq.symm ▸ Set.mem_range_self _)
    have hsrc : i ≠ source := fun eq => outside (eq.symm ▸ Set.mem_range_self _)
    rw [MachineTapes.setWork_elsewhere _ hraw _, MachineTapes.setWork_elsewhere _ retained _]
    exact (MachineTapes.setWork_elsewhere restored hraw _).trans
      ((MachineTapes.setWork_elsewhere moved hsrc _).trans (movedKeep i outside))

end RelativizedClasses
