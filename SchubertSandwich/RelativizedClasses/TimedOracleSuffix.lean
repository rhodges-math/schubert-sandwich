import SchubertSandwich.RelativizedClasses.TimedOraclePlacement
import Complexitylib.Models.TuringMachine.Combinators.Internal.Generic

/-! # Timed oracle runs that leave a parked work-tape suffix -/

namespace RelativizedClasses.TimedOracleMachine

open Complexity Complexity.TM

/-- Reserve a suffix of at least two tapes, with a separate advice tape in that suffix. -/
abbrev placeSuffix {k : ℕ} (M : TimedOracleMachine k) (extra : ℕ)
    (advice : Fin (0 + (k + 2) + (extra + 2))) (hAdvice : ¬placeWorkInMiddle 0 (k + 2) advice) :
    TimedOracleMachine (0 + (k + 2) + extra) where
  machine := placeWorkTM 0 (extra + 2) M.machine
  adviceTape := advice
  queryAt := fun q => (M.queryAt q).map fun call => (placeWorkIdx 0 (extra + 2) call.1, call.2)
  queryTape_ne_adviceTape := by
    intro q call hcall heq
    cases h : M.queryAt q with
    | none => simp only [h, Option.map_none, reduceCtorEq] at hcall
    | some c =>
      simp only [h, Option.map_some, Option.some.injEq] at hcall
      have he : placeWorkIdx 0 (extra + 2) c.1 = advice := (congrArg Prod.fst hcall).trans heq
      exact hAdvice (he ▸ placeWorkInMiddle_placeWorkIdx 0 (extra + 2) c.1)

private theorem placeSuffix_step_frame {k : ℕ} (M : TimedOracleMachine k) (oracle : Language)
    (extra : ℕ) (advice : Fin (0 + (k + 2) + (extra + 2)))
    (hAdvice : ¬placeWorkInMiddle 0 (k + 2) advice)
    (frame : Fin (0 + (k + 2) + (extra + 2)) → Tape)
    {c d : Cfg (k + 2) M.machine.Q} (h : M.step oracle c = some d) :
    ∃ next, (next = frame ∨ next = placeWorkFrameStep frame) ∧
      (M.placeSuffix extra advice hAdvice).step oracle
        (placeWorkCfg M.machine 0 (extra + 2) frame c) =
        some (placeWorkCfg M.machine 0 (extra + 2) next d) := by
  cases hq : M.queryAt c.state with
  | none =>
    have hordinary := (M.step_of_no_query oracle hq).symm.trans h
    have hnew := placeWorkTM_step_placeWorkCfg M.machine 0 (extra + 2) frame c
    rw [hordinary, Option.map_some] at hnew
    refine ⟨_, Or.inr rfl,
      ((M.placeSuffix extra advice hAdvice).step_of_no_query oracle ?_).trans hnew⟩
    simp only [placeSuffix, placeWorkCfg_state, hq, Option.map_none]
  | some call =>
    obtain ⟨tape, answer⟩ := call
    have hh : c.state ≠ M.machine.qhalt := by
      intro hc
      rw [M.step_of_halted oracle hc] at h
      contradiction
    have hd := Option.some.inj (h.symm.trans (M.step_of_query_instruction oracle hh hq))
    have hq' : (M.placeSuffix extra advice hAdvice).queryAt
        (placeWorkCfg M.machine 0 (extra + 2) frame c).state =
        some (placeWorkIdx 0 (extra + 2) tape, answer) := by
      simp only [placeSuffix, placeWorkCfg_state, hq, Option.map_some]
      rfl
    have hnew := (M.placeSuffix extra advice hAdvice).step_of_query_instruction oracle hh hq'
    have hwork := placeWorkCfg_work_middle M.machine 0 (extra + 2) frame c tape
    rw [hwork] at hnew
    rw [hd]
    exact ⟨frame, Or.inl rfl, hnew⟩

private theorem placeSuffix_step_mapped {k : ℕ} (M : TimedOracleMachine k) (oracle : Language)
    (extra : ℕ) (advice : Fin (0 + (k + 2) + (extra + 2)))
    (hAdvice : ¬placeWorkInMiddle 0 (k + 2) advice)
    (frame : Fin (0 + (k + 2) + (extra + 2)) → Tape)
    (hframe : ∀ i, ¬placeWorkInMiddle 0 (k + 2) i → (frame i).read ≠ Γ.start)
    {c d : Cfg (k + 2) M.machine.Q} (h : M.step oracle c = some d) :
    (M.placeSuffix extra advice hAdvice).step oracle
        (placeWorkCfg M.machine 0 (extra + 2) frame c) =
      some (placeWorkCfg M.machine 0 (extra + 2) frame d) := by
  obtain ⟨next, hnext, hr⟩ := placeSuffix_step_frame M oracle extra advice hAdvice frame h
  rcases hnext with rfl | rfl
  · exact hr
  have he : placeWorkCfg M.machine 0 (extra + 2) (placeWorkFrameStep frame) d =
      placeWorkCfg M.machine 0 (extra + 2) frame d := by
    refine Cfg.ext rfl rfl (funext fun i => ?_) rfl
    by_cases hm : placeWorkInMiddle 0 (k + 2) i
    · simp only [placeWorkCfg, dite_eq_left hm]
    · simp only [placeWorkCfg, dite_eq_right hm]
      exact transitionTape_eq_self (hframe i hm)
  exact hr.trans (congrArg some he)

/-- Adding parked work tapes after an oracle run preserves its transitions and time. -/
theorem placeSuffix_reachesIn_mapped {k : ℕ} (M : TimedOracleMachine k) (oracle : Language)
    (extra : ℕ) (advice : Fin (0 + (k + 2) + (extra + 2)))
    (hAdvice : ¬placeWorkInMiddle 0 (k + 2) advice)
    (frame : Fin (0 + (k + 2) + (extra + 2)) → Tape)
    (hframe : ∀ i, ¬placeWorkInMiddle 0 (k + 2) i → (frame i).read ≠ Γ.start)
    {c d : Cfg (k + 2) M.machine.Q} {t : ℕ} (h : M.ReachesIn oracle t c d) :
    (M.placeSuffix extra advice hAdvice).ReachesIn oracle t
      (placeWorkCfg M.machine 0 (extra + 2) frame c)
      (placeWorkCfg M.machine 0 (extra + 2) frame d) := by
  induction h with
  | zero => exact .zero
  | succ hs _ ih =>
    exact .succ (placeSuffix_step_mapped M oracle extra advice hAdvice frame hframe hs) ih

private theorem placeSuffix_reachesIn_frame {k : ℕ} (M : TimedOracleMachine k) (oracle : Language)
    (extra : ℕ) (advice : Fin (0 + (k + 2) + (extra + 2)))
    (hAdvice : ¬placeWorkInMiddle 0 (k + 2) advice)
    (frame : Fin (0 + (k + 2) + (extra + 2)) → Tape)
    {c d : Cfg (k + 2) M.machine.Q} {t : ℕ} (h : M.ReachesIn oracle t c d) :
    ∃ next, (M.placeSuffix extra advice hAdvice).ReachesIn oracle t
      (placeWorkCfg M.machine 0 (extra + 2) frame c)
      (placeWorkCfg M.machine 0 (extra + 2) next d) := by
  induction h generalizing frame with
  | zero => exact ⟨frame, .zero⟩
  | succ hs _ ih =>
    obtain ⟨middle, _, hstep⟩ := placeSuffix_step_frame M oracle extra advice hAdvice frame hs
    obtain ⟨next, hrest⟩ := ih middle
    exact ⟨next, .succ hstep hrest⟩

private abbrev extraAdviceTape (k : ℕ) : Fin (0 + (k + 2) + 2) := Fin.last (0 + (k + 2) + 1)

private theorem extraAdvice_outside (k : ℕ) :
    ¬placeWorkInMiddle 0 (k + 2) (post := 2) (extraAdviceTape k) := by
  intro h
  have hlt := h.2
  simp only [extraAdviceTape, Fin.val_last] at hlt
  omega

/-- Run a uniform machine while leaving the separate advice tape unused. -/
abbrev ignoreAdvice {k : ℕ} (M : TimedOracleMachine k) :=
  M.placeSuffix 0 (extraAdviceTape k) (extraAdvice_outside k)

end RelativizedClasses.TimedOracleMachine
