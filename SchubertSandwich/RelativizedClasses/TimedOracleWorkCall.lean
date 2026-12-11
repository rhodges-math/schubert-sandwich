import SchubertSandwich.RelativizedClasses.TimedOracleEntry
import SchubertSandwich.RelativizedClasses.TimedOracleRetarget
import SchubertSandwich.RelativizedClasses.TimedOracleWorkOutput

/-! # Timed oracle subroutines on work tapes -/

namespace RelativizedClasses.TimedOracleMachine

open Complexity
open scoped Classical

/-- The original input, advice, and output occupy separate work tapes. -/
abbrev workCall {k : ℕ} (M : TimedOracleMachine k) :=
  M.withInputOnWorkTape.onWorkOutput.enterFromParked

private abbrev workCallCfg {k : ℕ} (M : TimedOracleMachine k) (input : Tape)
    (c : Cfg (k + 2) M.machine.Q) :
    Cfg ((k + 1 + 1) + 2) M.withInputOnWorkTape.onWorkOutput.machine.Q :=
  M.withInputOnWorkTape.machine.retargetCfg (M.machine.retargetWrap input c)

/-- At entry the binary input and advice are parked on their work tapes. -/
def workCallEntry {k : ℕ} (M : TimedOracleMachine k) (input : Tape) (x advice : List Bool) :
    Cfg ((k + 1 + 1) + 2) M.workCall.machine.Q :=
  M.withInputOnWorkTape.onWorkOutput.parkedEntry (workCallCfg M input (M.initCfg x advice))

/-- The work-call entry places each word in its designated tape. -/
theorem workCallEntry_work {k : ℕ} (M : TimedOracleMachine k) (input : Tape)
    (x advice : List Bool) (i : Fin ((k + 1 + 1) + 2)) :
    let bits := if i.val = k + 2 then x else if i.val = M.adviceTape.val then advice else []
    (workCallEntry M input x advice).work i = (Tape.init (bits.map Γ.ofBool)).move Dir3.right := by
  dsimp only [workCallEntry, parkedEntry, workCallCfg, TM.retargetCfg, TM.retargetWrap]
  split
  · rename_i hi
    split
    · rename_i hj
      have hnx : i.val ≠ k + 2 := Nat.ne_of_lt hj
      have ha : (⟨i.val, hj⟩ : Fin (k + 2)) = M.adviceTape ↔ i.val = M.adviceTape.val :=
        ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
      simp only [initCfg, hnx, ↓reduceIte, ha]
      split <;> rfl
    · rename_i hj
      have hx : i.val = k + 2 := by omega
      simp only [initCfg, hx, ↓reduceIte]
  · rename_i hi
    have ht := i.isLt
    have hnx : i.val ≠ k + 2 := by omega
    have hna : i.val ≠ M.adviceTape.val := by
      have ha := M.adviceTape.isLt
      omega
    simp only [initCfg, hnx, hna, ↓reduceIte, List.map_nil]

/-- Run the subroutine once inside the physical work tapes. The real input
and output are stable, and the printed result lies on the last work tape. -/
theorem workCall_run {k : ℕ} (M : TimedOracleMachine k) (oracle : Language)
    (input : Tape) (hi : input.read ≠ Γ.start) {x advice result : List Bool} {time : ℕ}
    (hprint : M.PrintsAt oracle x advice result time) :
    ∃ d, M.workCall.ReachesIn oracle (time + 1) (workCallEntry M input x advice) d ∧
      M.workCall.machine.halted d ∧ d.input = input ∧ d.output = (Tape.init []).move Dir3.right ∧
      (d.work (Fin.last (k + 3))).HasOutput result := by
  obtain ⟨d, hrun, hhalt, hprint⟩ := hprint
  let start := M.initCfg x advice
  have hinv : start.input.StartInvariant := Tape.StartInvariant.init_ofBool x
  have hwrapped := M.withInputOnWorkTape_reachesIn_parked oracle hrun hinv input hi
  have hr := M.withInputOnWorkTape.onWorkOutput_reachesIn oracle hwrapped
  let base := M.withInputOnWorkTape.onWorkOutput
  have hwork (i : Fin ((k + 1 + 1) + 2)) :
      ((workCallCfg M input start).work i).head = 0 ∧
      ((workCallCfg M input start).work i).StartInvariant := by
    have he := workCallEntry_work M input x advice i
    let bits := if i.val = k + 2 then x else if i.val = M.adviceTape.val then advice else []
    change ((workCallCfg M input start).work i).move Dir3.right =
      (Tape.init (bits.map Γ.ofBool)).move Dir3.right at he
    have hh : (workCallCfg M input start).work i = Tape.init (bits.map Γ.ofBool) := by
      apply Tape.ext
      · have h := congrArg Tape.head he
        change ((workCallCfg M input start).work i).head + 1 = 0 + 1 at h
        change ((workCallCfg M input start).work i).head = 0
        omega
      · have hc := congrArg Tape.cells he
        simpa only [Tape.move_cells] using hc
    rw [hh]
    exact ⟨rfl, Tape.StartInvariant.init_ofBool bits⟩
  have hout : (workCallCfg M input start).output.read ≠ Γ.start := by
    change ((Tape.init []).move Dir3.right).read ≠ Γ.start
    decide
  have hentry := base.enterFromParked_reachesIn oracle hr rfl hi hout hwork
  refine ⟨base.afterEntry (workCallCfg M input d), hentry, ?_, rfl, rfl, ?_⟩
  · exact congrArg some hhalt
  · have he := TM.retargetCfg_work_last M.withInputOnWorkTape.machine
      (M.machine.retargetWrap input d)
    exact (Tape.hasOutput_congr (congrArg Tape.cells he) _).mpr hprint

end RelativizedClasses.TimedOracleMachine
