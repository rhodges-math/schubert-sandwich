import SchubertSandwich.RelativizedClasses.TimedOracleMachine
import Complexitylib.Models.TuringMachine.Combinators.Internal.Retarget
import Complexitylib.Models.TuringMachine.Combinators.Internal.SentinelStep

/-! # Retargeting the input of a timed oracle computation

A machine can read a prepared word on an additional work tape. Its original
work tapes hold the query and advice as before. The old input head is
simulated by the new work-tape head.
-/

noncomputable section

namespace RelativizedClasses
namespace TimedOracleMachine

open Complexity
open scoped Classical

variable {k : ℕ}

/-- Move the read-only input to the additional work tape, preserving the oracle instruction. -/
abbrev withInputOnWorkTape (M : TimedOracleMachine k) : TimedOracleMachine (k + 1) where
  machine := TM.retargetInput M.machine
  adviceTape := M.adviceTape.castSucc
  queryAt := fun q => (M.queryAt q).map fun call => (call.1.castSucc, call.2)
  queryTape_ne_adviceTape := by
    intro q call hcall heq
    cases h : M.queryAt q with
    | none => simp [h] at hcall
    | some c =>
      simp only [h, Option.map_some, Option.some.injEq] at hcall
      have hi := (congrArg Prod.fst hcall).trans heq
      exact M.queryTape_ne_adviceTape q c h
        (Fin.ext (congrArg (fun i : Fin (k + 3) => i.val) hi))

private theorem inputInvariant_of_step (M : TimedOracleMachine k) (oracle : Language)
    {c d : Cfg (k + 2) M.machine.Q} (h : M.step oracle c = some d)
    (hi : Tape.StartInvariant c.input) : Tape.StartInvariant d.input := by
  have hh : c.state ≠ M.machine.qhalt := by
    intro hc
    rw [M.step_of_halted oracle hc] at h
    contradiction
  cases hq : M.queryAt c.state with
  | none =>
    have hplain := (M.step_of_no_query oracle hq).symm.trans h
    have hc := TM.step_input_cells M.machine hplain
    simpa only [Tape.StartInvariant, hc] using hi
  | some call =>
    rcases call with ⟨tape, answer⟩
    have hd := Option.some.inj (h.symm.trans (M.step_of_query_instruction oracle hh hq))
    rw [hd]
    exact hi

private theorem withInputOnWorkTape_step_mapped (M : TimedOracleMachine k) (oracle : Language)
    {c d : Cfg (k + 2) M.machine.Q} (h : M.step oracle c = some d)
    (hinp : Tape.StartInvariant c.input) (realInput : Tape) :
    ∃ realNext, M.withInputOnWorkTape.step oracle (M.machine.retargetWrap realInput c) =
      some (M.machine.retargetWrap realNext d) := by
  cases hq : M.queryAt c.state with
  | none =>
    refine ⟨realInput.move (TM.idleDir realInput.read), ?_⟩
    have hs : M.withInputOnWorkTape.queryAt (M.machine.retargetWrap realInput c).state = none := by
      simp only [withInputOnWorkTape, TM.retargetWrap_state, hq, Option.map_none]
    exact (M.withInputOnWorkTape.step_of_no_query oracle hs).trans
      (TM.retargetInput_step_commute M.machine
        ((M.step_of_no_query oracle hq).symm.trans h) realInput hinp)
  | some call =>
    rcases call with ⟨tape, answer⟩
    have hh : c.state ≠ M.machine.qhalt := by
      intro hc
      rw [M.step_of_halted oracle hc] at h
      contradiction
    have he := Option.some.inj (h.symm.trans (M.step_of_query_instruction oracle hh hq))
    rw [he]
    refine ⟨realInput, ?_⟩
    have hwork : (M.machine.retargetWrap realInput c).work tape.castSucc = c.work tape :=
      TM.retargetWrap_work_lt M.machine realInput c _ tape.isLt
    have hq' : M.withInputOnWorkTape.queryAt (M.machine.retargetWrap realInput c).state =
        some (tape.castSucc, answer) := by
      simp only [withInputOnWorkTape, TM.retargetWrap_state, hq, Option.map_some]
      rfl
    have hnext := M.withInputOnWorkTape.step_of_query_instruction oracle hh hq'
    simp only [hwork] at hnext
    simpa only [TM.retargetWrap] using hnext

/-- The parked real input forms a stable frame throughout a work-input run. -/
theorem withInputOnWorkTape_reachesIn_parked (M : TimedOracleMachine k) (oracle : Language)
    {c d : Cfg (k + 2) M.machine.Q} {t : ℕ} (h : M.ReachesIn oracle t c d)
    (hinp : Tape.StartInvariant c.input) (realInput : Tape) (hreal : realInput.read ≠ Γ.start) :
    M.withInputOnWorkTape.ReachesIn oracle t
      (M.machine.retargetWrap realInput c) (M.machine.retargetWrap realInput d) := by
  induction h with
  | zero => exact .zero
  | @succ a b t d hstep _ ih =>
    refine .succ ?_ (ih (inputInvariant_of_step M oracle hstep hinp))
    cases hq : M.queryAt a.state with
    | none =>
      have hp := (M.step_of_no_query oracle hq).symm.trans hstep
      have hs := TM.retargetInput_step_commute M.machine hp realInput hinp
      have hr : realInput.move (TM.idleDir realInput.read) = realInput :=
        TM.transitionInput_eq_self hreal
      rw [hr] at hs
      exact (M.withInputOnWorkTape.step_of_no_query oracle (by
        simp only [withInputOnWorkTape, TM.retargetWrap_state, hq, Option.map_none])).trans hs
    | some call =>
      rcases call with ⟨tape, answer⟩
      have hh : a.state ≠ M.machine.qhalt := by
        intro hc
        rw [M.step_of_halted oracle hc] at hstep
        contradiction
      have he := Option.some.inj (hstep.symm.trans (M.step_of_query_instruction oracle hh hq))
      rw [he]
      have hwork : (M.machine.retargetWrap realInput a).work tape.castSucc = a.work tape :=
        TM.retargetWrap_work_lt M.machine realInput a _ tape.isLt
      have hstate : M.withInputOnWorkTape.queryAt (M.machine.retargetWrap realInput a).state =
          some (tape.castSucc, answer) := by
        simp only [withInputOnWorkTape, TM.retargetWrap_state, hq, Option.map_some]
        rfl
      have hnext := M.withInputOnWorkTape.step_of_query_instruction oracle hh hstate
      simp only [hwork] at hnext
      simpa only [TM.retargetWrap] using hnext

end TimedOracleMachine
end RelativizedClasses
