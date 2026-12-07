import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.BinaryUnaryExpansion
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RegisterDiscipline
import Mathlib.Tactic.FinCases
import Complexitylib.Classes.P.Cobham.Internal.Iterate

/-! # Expanding a compact scratch budget into a parked counter tape -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Run a binary countdown and park the resulting unary register. -/
def prepareUnaryRegisterTM : TM 2 :=
  seqTM unaryExpansionTM.retargetOutput (rewindWorkTM 1)

/-- A unary register is the parked tape of exactly that many one bits. -/
theorem registerWord_replicate_true (amount : ℕ) :
    registerWord (List.replicate amount true) = regTape amount := by
  refine Tape.ext (by rfl) ?_
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    by_cases inside : i < amount
    · change (Tape.init ((List.replicate amount true).map Γ.ofBool)).cells (i + 1) = _
      rw [Tape.init_ofBool_cells_lt _ _ (by simpa using inside), List.getElem_replicate]
      simp [regTape, regCells, Γ.ofBool, show i + 1 ≤ amount by omega]
    · change (Tape.init ((List.replicate amount true).map Γ.ofBool)).cells (i + 1) = _
      rw [Tape.init_ofBool_cells_ge _ _ (by simpa using Nat.le_of_not_gt inside)]
      simp [regTape, regCells, show ¬i + 1 ≤ amount by omega]

/-- The binary budget is on tape zero and tape one is initially blank. -/
def prepareUnaryRegisterEntry (input : Tape) (bits : List Bool) : MachineTapes 2 :=
  ⟨input, fun i => if i = 0 then registerWord bits else parkedBlank, parkedBlank⟩

private theorem prepareUnaryRegister_entry (input : Tape) (bits : List Bool) :
    (prepareUnaryRegisterEntry input bits).atState unaryExpansionTM.retargetOutput.qstart =
      unaryExpansionTM.retargetCfg (unaryExpansionEntry input bits) := by
  refine Cfg.ext ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · funext i
    fin_cases i <;> rfl
  · rfl

/-- Prepare the capacity counter with space proportional to the allocated register. -/
theorem prepareUnaryRegister_run (input : Tape) (parked : Parked input)
    (invariant : input.StartInvariant) (bits : List Bool) (inputLength : ℕ)
    (fit : input.head ≤ inputLength + 1) :
    let entry := prepareUnaryRegisterEntry input bits
    let capacity := Nat.fromBitsLE bits
    ∃ last,
      WorkspaceBetween prepareUnaryRegisterTM entry last inputLength
        (2 * (capacity + bits.length + 4) + 2) ∧
      last.input = input ∧ last.output = parkedBlank ∧ last.work 1 = regTape capacity ∧
      last.Parked ∧ last.Markers := by
  let capacity := Nat.fromBitsLE bits
  let entry := prepareUnaryRegisterEntry input bits
  let emit := unaryExpansionTM.retargetOutput
  let rewind := rewindWorkTM (1 : Fin 2)
  obtain ⟨safe, finish, time, _, trace, stop, keepInput, _, outputCells⟩ :=
    unaryExpansion_run input parked bits inputLength fit
  have firstSpace := unaryExpansionTM.retargetOutput_keepsWindow_of_reaches _ safe
  rw [← prepareUnaryRegister_entry] at firstSpace
  let after := unaryExpansionTM.retargetCfg finish
  have run : emit.reachesIn time (entry.atState emit.qstart) after := by
    rw [prepareUnaryRegister_entry]
    exact unaryExpansionTM.retargetOutput_reachesIn_retargetCfg_frame trace
  have markers : CfgStartInvariant (entry.atState emit.qstart) := by
    refine ⟨invariant, fun i => ?_, startInvariant_initNil.move .right⟩
    fin_cases i
    · exact registerWord_invariant bits
    · exact startInvariant_initNil.move .right
  have finishedMarkers := reachesIn_startInvariant run markers.1 markers.2.1 markers.2.2
  let once : MachineTapes 2 := ⟨after.input, after.work, after.output⟩
  let middle := once.advanceMarkers
  have endEq : after = once.atState emit.qhalt := Cfg.ext stop rfl rfl rfl
  have firstRun : WorkspaceBetween emit entry once inputLength
      (capacity + bits.length + 4) := ⟨firstSpace, time, endEq ▸ run⟩
  have cleanInput : middle.input = input := by
    change transitionInput finish.input = input
    rw [keepInput, transitionInput_eq_self parked.read_ne_start]
  have cleanOut : middle.output = parkedBlank :=
    transitionTape_eq_self (t := parkedBlank) parked_parkedBlank.read_ne_start
  have middleMarkers (i : Fin 2) : (middle.work i).StartInvariant := by
    change (transitionTape (after.work i)).StartInvariant
    rw [transitionTape_of_startInvariant (finishedMarkers.2.1 i)]
    exact finishedMarkers.2.1 i
  have stillParked : middle.Parked := by
    refine ⟨cleanInput ▸ parked, fun i => ?_, cleanOut ▸ parked_parkedBlank⟩
    change Parked (transitionTape (after.work i))
    rw [transitionTape_of_startInvariant (finishedMarkers.2.1 i)]
    exact ⟨le_max_right _ _, (finishedMarkers.2.1 i).2⟩
  have middleFits : (middle.atState rewind.qstart).WithinDecisionSpace inputLength
      (capacity + bits.length + 4) := by
    have bounded := firstSpace _ (TM.reaches_of_reachesIn run)
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · change (transitionTape (after.work i)).head ≤ _
      rw [transitionTape_of_startInvariant (finishedMarkers.2.1 i)]
      exact max_le (bounded.1.1 i) (by omega)
    · change middle.input.head ≤ _
      rw [cleanInput]
      omega
    · change middle.output.head ≤ _
      rw [cleanOut]
      change 1 ≤ _
      omega
  let last := middle.setWork 1 ⟨1, (middle.work 1).cells⟩
  have parkedAnswer := rewindWorkTM_between 1 middle inputLength (capacity + bits.length + 4)
    stillParked (middleMarkers 1) middleFits
  have finalTape : last.work 1 = regTape capacity := by
    change Function.update middle.work 1 ⟨1, (middle.work 1).cells⟩ 1 = _
    rw [Function.update_self]
    refine Tape.ext (by rfl) ?_
    change (transitionTape (after.work 1)).cells = _
    rw [transitionTape_cells _ (finishedMarkers.2.1 1).2]
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, show after.work (Fin.last 1) = finish.output
      from TM.retargetCfg_work_last unaryExpansionTM finish]
    rw [← registerWord_replicate_true]
    exact outputCells
  have joined := (firstRun.mono (by omega :
      capacity + bits.length + 4 ≤ 2 * (capacity + bits.length + 4) + 2)).seq
    (by omega) markers (parkedAnswer.mono (by omega))
  have finalMarkers : middle.Markers :=
    ⟨by rw [cleanInput]; exact invariant, middleMarkers,
      by rw [cleanOut]; exact startInvariant_initNil.move .right⟩
  exact ⟨last, joined, cleanInput, cleanOut, finalTape, stillParked.rewindAt _,
    finalMarkers.rewindAt _⟩

end RelativizedClasses
