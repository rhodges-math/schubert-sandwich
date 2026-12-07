import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.EmbeddedTapeBoundaries
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RegisterDiscipline
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.BoundedApplyFrame
import Mathlib.Tactic.FinCases

/-! # Pairing two short controller words and parking the result -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Construct the nested packet on a selected destination and leave it at cell one. -/
noncomputable def pairParkedRegistersTM {n : ℕ} (slots : Fin 3 ↪ Fin n) : TM n :=
  seqTM (embedWorkTM pairTwoWorkTM slots) (rewindWorkTM (slots 2))

private theorem binaryPrefix_cells {tape : Tape} {word : List Bool}
    (start : tape.StartInvariant) (binary : tape.HasBinaryPrefix word) :
    tape.cells = (registerWord word).cells := by
  funext i
  cases i with
  | zero => exact start.1
  | succ i =>
    by_cases inside : i < word.length
    · exact (binary.2.1 i inside).trans (Tape.init_ofBool_cells_lt word i inside).symm
    · have beyond := Nat.le_of_not_gt inside
      exact (binary.2.2 i beyond).trans (Tape.init_ofBool_cells_ge word i beyond).symm

/-- Pair emission uses the packed registers rather than reading or copying the original input. -/
theorem pairParkedRegisters_run {n : ℕ} (slots : Fin 3 ↪ Fin n)
    (first : MachineTapes n) (a b : List Bool) (inputLength capacity : ℕ)
    (parked : first.Parked) (markers : first.Markers) (fit : first.RegistersFit capacity)
    (fitsInput : first.input.head ≤ inputLength + 1) (blank : first.output = parkedBlank)
    (storedA : first.work (slots 0) = registerWord a)
    (storedB : first.work (slots 1) = registerWord b)
    (dest : first.work (slots 2) = parkedBlank)
    (timeFits : pairInputWorkTime a b + 1 ≤ capacity) :
    ∃ last, WorkspaceBetween (pairParkedRegistersTM slots) first last inputLength
        (2 * capacity + 2) ∧
      last.Parked ∧ last.Markers ∧ last.RegistersFit capacity ∧
      last.input = first.input ∧ last.output = parkedBlank ∧
      last.work (slots 2) = registerWord (pair a b) ∧
      ∀ i, i ∉ Set.range slots → last.work i = first.work i := by
  let localStart : MachineTapes 3 :=
    ⟨first.input, (pairTwoWorkEntry first.input a b).work, parkedBlank⟩
  obtain ⟨ended, trace, stop, sameInput, realOutput, _, _, paired⟩ :=
    pairTwoWork_run first.input parked.1 a b
  let localLast : MachineTapes 3 := ⟨ended.input, ended.work, ended.output⟩
  have startEq : localStart.atState pairTwoWorkTM.qstart = pairTwoWorkEntry first.input a b := rfl
  have finalEq : localLast.atState pairTwoWorkTM.qhalt = ended := Cfg.ext stop.symm rfl rfl rfl
  have localInit (i : Fin 3) : localStart.work i =
      if i = 0 then registerWord a else if i = 1 then registerWord b else parkedBlank := by
    fin_cases i <;> rfl
  have localMarkers : localStart.Markers := by
    refine ⟨markers.1, fun i => ?_, startInvariant_initNil.move .right⟩
    fin_cases i
    · exact registerWord_invariant a
    · exact registerWord_invariant b
    · exact startInvariant_initNil.move .right
  have localFits : (localStart.atState pairTwoWorkTM.qstart).WithinDecisionSpace inputLength 1 := by
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · fin_cases i <;> exact le_rfl
    · change first.input.head ≤ inputLength + 1 + 1
      omega
    · change 1 ≤ 1 + 1
      decide
  rw [← startEq, ← finalEq] at trace
  have localRun : WorkspaceBetween pairTwoWorkTM localStart localLast inputLength capacity :=
    (WorkspaceBetween.of_timed localFits trace).mono (by omega)
  have lastMarkers := reachesIn_startInvariant trace
    localMarkers.1 localMarkers.2.1 localMarkers.2.2
  have aFits : a.length ≤ capacity := by unfold pairInputWorkTime at timeFits; omega
  have bFits : b.length ≤ capacity := by unfold pairInputWorkTime at timeFits; omega
  have localEnds : localLast.RegistersFit capacity := by
    intro i
    have reach := TM.reaches_of_reachesIn trace
    refine ⟨(localRun.1 _ reach).1.1 i, fun j beyond => ?_⟩
    have cells := work_cells_outside_window reach localRun.1 i beyond
    change (localLast.work i).cells j = (localStart.work i).cells j at cells
    rw [cells, localInit]
    split
    · exact registerWord_blank_after j (by omega)
    · split
      · exact registerWord_blank_after j (by omega)
      · exact registerWord_blank_after (word := []) j (by simp; omega)
  let middle := localLast.embed slots first.work
  have midKeep (i : Fin n) (outside : i ∉ Set.range slots) : middle.work i = first.work i :=
    localLast.embed_outside slots first.work outside
  have middleFit : middle.RegistersFit capacity := by
    intro i
    by_cases selected : i ∈ Set.range slots
    · obtain ⟨j, rfl⟩ := selected
      change ((localLast.embed slots first.work).work (slots j)).head ≤ _ ∧ _
      rw [MachineTapes.embed_at]
      exact localEnds j
    · rw [midKeep i selected]
      exact fit i
  have startSame : localStart.embed slots first.work = first := by
    refine MachineTapes.ext_work rfl ?_ blank.symm
    intro i
    by_cases selected : i ∈ Set.range slots
    · obtain ⟨j, rfl⟩ := selected
      rw [MachineTapes.embed_at]
      fin_cases j
      · exact storedA.symm
      · exact storedB.symm
      · exact dest.symm
    · exact MachineTapes.embed_outside _ _ _ selected
  have started := localRun.embed slots first.work (fun i _ => parked.2.1 i)
    (fun i _ => (fit i).1)
  rw [startSame] at started
  have middleMarkers : middle.Markers := by
    refine ⟨lastMarkers.1, fun i => ?_, lastMarkers.2.2⟩
    by_cases selected : i ∈ Set.range slots
    · obtain ⟨j, rfl⟩ := selected
      exact (localLast.embed_at slots first.work j).symm ▸ lastMarkers.2.1 j
    · rw [midKeep i selected]
      exact markers.2.1 i
  let next := middle.advanceMarkers
  let last := next.rewindAt (slots 2)
  have pos : 1 ≤ capacity := by omega
  have ready := middleMarkers.parked_after_seam
  have nextFit := middleFit.after_seam pos middleMarkers
  have nextMarkers := middleMarkers.after_seam
  have inputEq : next.input = first.input := by
    change transitionInput ended.input = first.input
    rw [sameInput, transitionInput_eq_self parked.1.read_ne_start]
  have outputEq : next.output = parkedBlank := by
    change transitionTape ended.output = parkedBlank
    rw [realOutput]
    exact transitionTape_eq_self (t := parkedBlank) (registerWord_parked []).read_ne_start
  have rewind := rewindWorkTM_between (slots 2) next inputLength capacity ready
    (nextMarkers.2.1 _) (MachineTapes.within _ nextFit (by rwa [inputEq])
      (by rw [outputEq]; rfl))
  have capacity' : capacity + (capacity + 2) ≤ 2 * capacity + 2 := by omega
  have combined := (started.mono (by omega : capacity ≤ 2 * capacity + 2)).seq (by omega)
    (markers.cfg _) (rewind.mono capacity')
  refine ⟨last, combined, ready.rewindAt _, nextMarkers.rewindAt _,
    nextFit.rewindAt _ pos, inputEq, outputEq, ?_, ?_⟩
  · apply MachineTapes.rewindAt_eq_registerWord
    change (transitionTape (middle.work (slots 2))).cells = _
    rw [transitionTape_cells _ (middleMarkers.2.1 _).2]
    change ((localLast.embed slots first.work).work (slots 2)).cells = _
    rw [MachineTapes.embed_at]
    exact binaryPrefix_cells (lastMarkers.2.1 2) paired
  · intro i outside
    have different : i ≠ slots 2 := fun eq => outside (eq.symm ▸ Set.mem_range_self _)
    rw [show last.work i = next.work i from MachineTapes.setWork_elsewhere _ different _]
    change transitionTape (middle.work i) = first.work i
    rw [midKeep i outside]
    exact transitionTape_eq_self (parked.2.1 i).read_ne_start

end RelativizedClasses
