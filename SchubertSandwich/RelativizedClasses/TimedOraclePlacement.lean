import SchubertSandwich.RelativizedClasses.TimedOracleMachine
import Complexitylib.Models.TuringMachine.Placement

/-! # Placing timed oracle work on a block of tapes

Extra tapes with parked heads retain their contents during a placed run.
The oracle instruction reads the relocated query tape and updates only
the control state, as in the source machine.
-/

noncomputable section
namespace RelativizedClasses.TimedOracleMachine

open Complexity
open scoped Classical

variable {k : ℕ}

/-- Prepend parked work tapes without changing the source program or advice format. -/
abbrev placePrefix (M : TimedOracleMachine k) (extra : ℕ) :
    TimedOracleMachine (extra + k) where
  machine := TM.placeWorkTM extra 0 M.machine
  adviceTape := TM.placeWorkIdx extra 0 M.adviceTape
  queryAt := fun q => (M.queryAt q).map fun call => (TM.placeWorkIdx extra 0 call.1, call.2)
  queryTape_ne_adviceTape := by
    intro q call hcall heq
    cases h : M.queryAt q with
    | none => simp [h] at hcall
    | some c =>
      simp only [h, Option.map_some, Option.some.injEq] at hcall
      exact M.queryTape_ne_adviceTape q c h
        (TM.placeWorkIdx_injective extra 0 ((congrArg Prod.fst hcall).trans heq))

private theorem placePrefix_step_mapped (M : TimedOracleMachine k) (oracle : Language)
    (extra : ℕ) (frame : Fin (extra + k + 2) → Tape)
    (hframe : ∀ i, ¬TM.placeWorkInMiddle extra (k + 2) (post := 0) i → (frame i).read ≠ Γ.start)
    {c d : Cfg (k + 2) M.machine.Q} (h : M.step oracle c = some d) :
    (M.placePrefix extra).step oracle (TM.placeWorkCfg M.machine extra 0 frame c) =
      some (TM.placeWorkCfg M.machine extra 0 frame d) := by
  cases hq : M.queryAt c.state with
  | none =>
    have hordinary := (M.step_of_no_query oracle hq).symm.trans h
    have hnew := TM.placeWorkTM_step_placeWorkCfg_stable M.machine extra 0 frame c hframe
    rw [hordinary, Option.map_some] at hnew
    refine ((M.placePrefix extra).step_of_no_query oracle ?_).trans hnew
    simp only [placePrefix, TM.placeWorkCfg_state, hq, Option.map_none]
  | some call =>
    rcases call with ⟨tape, answer⟩
    have hhalt : c.state ≠ M.machine.qhalt := by
      intro he
      rw [M.step_of_halted oracle he] at h
      contradiction
    have hd := Option.some.inj (h.symm.trans (M.step_of_query_instruction oracle hhalt hq))
    have hq' : (M.placePrefix extra).queryAt (TM.placeWorkCfg M.machine extra 0 frame c).state =
        some (TM.placeWorkIdx extra 0 tape, answer) := by
      simp only [placePrefix, TM.placeWorkCfg_state, hq, Option.map_some]
      rfl
    have hnew := (M.placePrefix extra).step_of_query_instruction oracle hhalt hq'
    rw [hd]
    simp only [TM.placeWorkCfg_work_middle] at hnew
    simpa only [TM.placeWorkCfg] using hnew

/-- Placed oracle work gives the same run in the same number of steps,
preserving extra tapes whose heads are off their start markers. -/
theorem placePrefix_reachesIn_mapped (M : TimedOracleMachine k) (oracle : Language)
    (extra : ℕ) (frame : Fin (extra + k + 2) → Tape)
    (hframe : ∀ i, ¬TM.placeWorkInMiddle extra (k + 2) (post := 0) i → (frame i).read ≠ Γ.start)
    {c d : Cfg (k + 2) M.machine.Q} {t : ℕ} (h : M.ReachesIn oracle t c d) :
    (M.placePrefix extra).ReachesIn oracle t (TM.placeWorkCfg M.machine extra 0 frame c)
      (TM.placeWorkCfg M.machine extra 0 frame d) := by
  induction h with
  | zero => exact .zero
  | succ hstep _ ih => exact .succ (placePrefix_step_mapped M oracle extra frame hframe hstep) ih

end RelativizedClasses.TimedOracleMachine
