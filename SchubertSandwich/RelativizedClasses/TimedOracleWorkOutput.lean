import SchubertSandwich.RelativizedClasses.TimedOracleMachine
import Complexitylib.Models.TuringMachine.Lift

/-! # Writing timed oracle work to an extra tape

During a subroutine call the real output stays parked. The simulated
output tape becomes an additional work tape, and all oracle instructions
read the relocated query tapes.
-/

noncomputable section
namespace RelativizedClasses.TimedOracleMachine

open Complexity
open scoped Classical

variable {k : ℕ}

/-- Write the simulated output to the additional work tape. -/
abbrev onWorkOutput (M : TimedOracleMachine k) : TimedOracleMachine (k + 1) where
  machine := M.machine.retargetOutput
  adviceTape := M.adviceTape.castSucc
  queryAt := fun q => (M.queryAt q).map fun call => (call.1.castSucc, call.2)
  queryTape_ne_adviceTape := by
    intro q call hcall heq
    cases h : M.queryAt q with
    | none => simp [h] at hcall
    | some c =>
      simp only [h, Option.map_some, Option.some.injEq] at hcall
      have hi := (congrArg Prod.fst hcall).trans heq
      exact M.queryTape_ne_adviceTape q c h (Fin.ext (congrArg (fun i : Fin (k + 3) => i.val) hi))

private theorem onWorkOutput_step (M : TimedOracleMachine k) (oracle : Language)
    {c d : Cfg (k + 2) M.machine.Q} (h : M.step oracle c = some d) :
    M.onWorkOutput.step oracle (M.machine.retargetCfg c) = some (M.machine.retargetCfg d) := by
  cases hq : M.queryAt c.state with
  | none =>
    have hs : M.onWorkOutput.queryAt (M.machine.retargetCfg c).state = none := by
      simp only [onWorkOutput, TM.retargetCfg_state, hq, Option.map_none]
    rw [M.onWorkOutput.step_of_no_query oracle hs, TM.retargetOutput_step_retargetCfg,
      ← M.step_of_no_query oracle hq, h, Option.map_some]
  | some call =>
    rcases call with ⟨tape, answer⟩
    have hh : c.state ≠ M.machine.qhalt := by
      intro hc
      rw [M.step_of_halted oracle hc] at h
      contradiction
    have hd := Option.some.inj (h.symm.trans (M.step_of_query_instruction oracle hh hq))
    rw [hd]
    have hwork : (M.machine.retargetCfg c).work tape.castSucc = c.work tape :=
      TM.retargetCfg_work_lt M.machine c _ tape.isLt
    have hs : M.onWorkOutput.queryAt (M.machine.retargetCfg c).state =
      some (tape.castSucc, answer) := by
      simp only [onWorkOutput, TM.retargetCfg_state, hq, Option.map_some]
      rfl
    have ht := M.onWorkOutput.step_of_query_instruction oracle hh hs
    simp only [hwork] at ht
    exact ht

/-- Moving the output to a work tape preserves the exact run. -/
theorem onWorkOutput_reachesIn (M : TimedOracleMachine k) (oracle : Language)
    {c d : Cfg (k + 2) M.machine.Q} {steps : ℕ} (h : M.ReachesIn oracle steps c d) :
    M.onWorkOutput.ReachesIn oracle steps (M.machine.retargetCfg c) (M.machine.retargetCfg d) := by
  induction h with
  | zero => exact .zero
  | succ hs _ ih => exact .succ (onWorkOutput_step M oracle hs) ih

end RelativizedClasses.TimedOracleMachine
