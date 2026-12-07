import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ShortHeaderRead
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.PairWorkRegisters
import Complexitylib.Models.TuringMachine.Subroutines.ParkRewind
import Complexitylib.Classes.P.Cobham.Internal.Iterate

/-! # Read and repark the short header of an indexed request -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Read the first paired word into work tape zero, then repark both heads at cell one. -/
def readoutHeaderTM : TM 1 :=
  seqTM parkedHeaderTM.retargetOutput (parkRewindTM [0])

/-- The long input and its short header use the same read-only tape before and after parsing. -/
def readoutHeaderEntry (header tail : List Bool) : MachineTapes 1 :=
  ⟨registerWord (pair header tail), fun _ => parkedBlank, parkedBlank⟩

/-- The parsed header is canonical on its parked work tape. -/
def readoutHeaderExit (header tail : List Bool) : MachineTapes 1 :=
  ⟨registerWord (pair header tail), fun _ => registerWord header, parkedBlank⟩

/-- Only the length of the header contributes to the parser's additional workspace. -/
theorem readoutHeader_between (header tail : List Bool) :
    WorkspaceBetween readoutHeaderTM (readoutHeaderEntry header tail)
      (readoutHeaderExit header tail)
      (pair header tail).length (40 * (header.length + 1)) := by
  let inputWord := pair header tail
  let first := readoutHeaderEntry header tail
  let last := readoutHeaderExit header tail
  let parse := parkedHeaderTM.retargetOutput
  let rewind : TM 1 := parkRewindTM [0]
  let B := 2 * header.length + 4
  obtain ⟨finish, parsed, stop, headerOutput⟩ := parkedHeaderTM_pair_run header tail
  let done := parkedHeaderTM.retargetCfg finish
  have parseRun : parse.reachesIn (2 * header.length + 2) (first.atState parse.qstart) done := by
    have start :
        first.atState parse.qstart =
          parkedHeaderTM.retargetCfg
            ⟨parkedHeaderTM.qstart, registerWord inputWord, Fin.elim0, parkedBlank⟩ := by
      apply Cfg.ext rfl rfl _ rfl
      funext i
      have he : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    rw [start]
    exact parkedHeaderTM.retargetOutput_reachesIn_retargetCfg_frame parsed
  let after : MachineTapes 1 := ⟨done.input, done.work, done.output⟩
  let middle := after.advanceMarkers
  have hstart : CfgStartInvariant (first.atState parse.qstart) :=
    ⟨registerWord_invariant inputWord, fun _ => startInvariant_initNil.move .right,
      startInvariant_initNil.move .right⟩
  have firstFits :
      (first.atState parse.qstart).WithinDecisionSpace inputWord.length 1 := by
    refine ⟨⟨fun _ => le_rfl, ?_⟩, ?_⟩
    · change 1 ≤ inputWord.length + 1 + 1
      omega
    · change 1 ≤ 1 + 1
      omega
  have done_eq : done = after.atState parse.qhalt := Cfg.ext stop rfl rfl rfl
  have firstRun : WorkspaceBetween parse first after inputWord.length B :=
    (WorkspaceBetween.of_timed firstFits (done_eq ▸ parseRun)).mono (by unfold B; omega)
  have doneInvariant := reachesIn_startInvariant parseRun hstart.1 hstart.2.1 hstart.2.2
  have middleInputInv : middle.input.StartInvariant := doneInvariant.1.move _
  have middleWorkInv (i : Fin 1) : (middle.work i).StartInvariant := by
    change (transitionTape (done.work i)).StartInvariant
    rw [transitionTape_of_startInvariant (doneInvariant.2.1 i)]
    exact doneInvariant.2.1 i
  have middleOutput : middle.output = parkedBlank :=
    transitionTape_eq_self parked_parkedBlank.read_ne_start
  have inputHead : middle.input.head ≤ B := by
    have h := (head_le_start_add_of_reachesIn parse parseRun).1
    change done.input.head ≤ 1 + (2 * header.length + 2) at h
    change (transitionInput done.input).head ≤ B
    unfold transitionInput
    cases idleDir done.input.read <;> simp only [Tape.move] <;> unfold B <;> omega
  have workHead (i : Fin 1) : (middle.work i).head ≤ B := by
    have h := (head_le_start_add_of_reachesIn parse parseRun).2.2 i
    change (done.work i).head ≤ 1 + (2 * header.length + 2) at h
    have hNext := head_transitionTape_le (doneInvariant.2.1 i).1 h
    change (transitionTape (done.work i)).head ≤ 2 * header.length + 4
    omega
  have inputCells : middle.input.cells = (registerWord inputWord).cells := by
    exact (transitionInput_cells done.input).trans (input_cells_eq_of_reachesIn parseRun)
  have headerCells (i : Fin 1) : (middle.work i).cells = (registerWord header).cells := by
    have hi : i = Fin.last 0 := Subsingleton.elim _ _
    subst i
    change (transitionTape (done.work (Fin.last 0))).cells = _
    rw [transitionTape_cells _ (doneInvariant.2.1 _).2,
      show done.work (Fin.last 0) = finish.output from parkedHeaderTM.retargetCfg_work_last finish]
    exact headerOutput.cells_eq_init (show finish.output.cells 0 = Γ.start from
      (doneInvariant.2.1 (Fin.last 0)).1)
  have middleFits :
      (middle.atState rewind.qstart).WithinDecisionSpace inputWord.length B := by
    refine ⟨⟨workHead, ?_⟩, ?_⟩
    · have h := inputHead
      change middle.input.head ≤ inputWord.length + B + 1
      omega
    · change middle.output.head ≤ B + 1
      rw [middleOutput]
      change 1 ≤ B + 1
      omega
  have check := parkRewindTM_hoareTime ([0] : List (Fin 1)) (by simp) B (by unfold B; omega)
    middle.input middle.work middle.output middleInputInv middleWorkInv
    (middleOutput ▸ startInvariant_initNil.move .right) inputHead (fun i _ => workHead i)
  obtain ⟨endCfg, time, timeBound, timed, halted, endedInput, endedWork, endedOutput⟩ :=
    check middle.input middle.work middle.output ⟨rfl, rfl, rfl⟩
  have end_eq : endCfg = last.atState rewind.qhalt := by
    apply Cfg.ext halted
    · exact endedInput.trans (Tape.ext rfl inputCells)
    · funext i
      rw [endedWork]
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change (if (0 : Fin 1) ∈ [0] then (⟨1, (middle.work 0).cells⟩ : Tape)
        else parkTape (middle.work 0)) = _
      rw [ite_eq_left (List.mem_singleton.mpr rfl)]
      exact Tape.ext rfl (headerCells 0)
    · exact endedOutput.trans (by rw [middleOutput]; rfl)
  have finalRun : WorkspaceBetween rewind middle last inputWord.length
      (40 * (header.length + 1)) := by
    have H : B + time ≤ 40 * (header.length + 1) := by
      simp only [List.length_singleton, Nat.one_mul] at timeBound
      rw [max_eq_right (by omega : B + 2 ≤ B + 3 + 1)] at timeBound
      unfold B at *
      omega
    exact (WorkspaceBetween.of_timed middleFits (end_eq ▸ timed)).mono H
  exact (firstRun.mono (by unfold B; omega)).seq (by omega) hstart finalRun

end RelativizedClasses
