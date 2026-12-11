import SchubertSandwich.RelativizedClasses.TimedOracleMachine
import Complexitylib.Models.TuringMachine.Combinators.Internal.Seq

/-! # Sequencing ordinary work and timed oracle work

Each phase retains its source steps and its oracle instructions, with one
ordinary transition between the two phases.
-/

noncomputable section

namespace RelativizedClasses
namespace TimedOracleMachine

open Complexity
open scoped Classical

variable {k : ℕ}

/-- Treat an ordinary machine as a timed oracle machine with no calls. -/
abbrev ofPlain (machine : TM (k + 2)) (adviceTape : Fin (k + 2)) : TimedOracleMachine k where
  machine := machine
  adviceTape := adviceTape
  queryAt := fun _ => none
  queryTape_ne_adviceTape := by
    intro _ _ h
    contradiction

/-- Run two timed oracle machines on the same tapes, preserving both sets of oracle instructions. -/
abbrev sequence (first last : TimedOracleMachine k) (hshared : first.adviceTape = last.adviceTape) :
    TimedOracleMachine k where
  machine := TM.seqTM first.machine last.machine
  adviceTape := last.adviceTape
  queryAt := fun
    | .inl state => if state = first.machine.qhalt then none
        else (first.queryAt state).map fun call => (call.1, Sum.inl ∘ call.2)
    | .inr state => (last.queryAt state).map fun call => (call.1, Sum.inr ∘ call.2)
  queryTape_ne_adviceTape := by
    rintro (q | q) call hcall heq
    · by_cases hq : q = first.machine.qhalt
      · simp [hq] at hcall
      · cases h : first.queryAt q with
        | none => simp [hq, h] at hcall
        | some c =>
          simp only [hq, ↓reduceIte, h, Option.map_some, Option.some.injEq] at hcall
          exact first.queryTape_ne_adviceTape q c h
            ((congrArg Prod.fst hcall).trans (heq.trans hshared.symm))
    · cases h : last.queryAt q with
      | none => simp [h] at hcall
      | some c =>
        simp only [h, Option.map_some, Option.some.injEq] at hcall
        exact last.queryTape_ne_adviceTape q c h ((congrArg Prod.fst hcall).trans heq)

/-- Every transition of an ordinary stage is also an oracle-machine transition. -/
theorem ofPlain_reachesIn {k : ℕ} (tm : TM (k + 2)) (advice : Fin (k + 2)) (oracle : Language)
    {c d : Cfg (k + 2) tm.Q} {t : ℕ} (h : tm.reachesIn t c d) :
    (ofPlain tm advice).ReachesIn oracle t c d := by
  induction h with
  | zero => exact .zero
  | step hs _ ih =>
    exact .succ (((ofPlain tm advice).step_of_no_query oracle rfl).trans hs) ih

/-- The second stage begins with the ordinary sequential transition on all tapes. -/
def sequenceStart (last first : TimedOracleMachine k)
    (c : Cfg (k + 2) first.machine.Q) : Cfg (k + 2) last.machine.Q where
  state := last.machine.qstart
  input := TM.transitionInput c.input
  work := fun i => TM.transitionTape (c.work i)
  output := TM.transitionTape c.output

variable (first last : TimedOracleMachine k) (hshared : first.adviceTape = last.adviceTape)
variable (oracle : Language)

private theorem sequence_left_step {c d : Cfg (k + 2) first.machine.Q}
    (h : first.step oracle c = some d) :
    (sequence first last hshared).step oracle (TM.phase1Wrap first.machine last.machine c) =
      some (TM.phase1Wrap first.machine last.machine d) := by
  have hhalt : c.state ≠ first.machine.qhalt := by
    intro hc
    rw [first.step_of_halted oracle hc] at h
    contradiction
  cases hs : first.queryAt c.state with
  | none =>
    have hs' : (sequence first last hshared).queryAt
        (TM.phase1Wrap first.machine last.machine c).state = none := by
      simp [sequence, TM.phase1Wrap, hhalt, hs]
    exact ((sequence first last hshared).step_of_no_query oracle hs').trans
      (TM.seqTM_phase1_step first.machine last.machine
        ((first.step_of_no_query oracle hs).symm.trans h))
  | some call =>
    rcases call with ⟨tape, answer⟩
    have he := Option.some.inj (h.symm.trans (first.step_of_query_instruction oracle hhalt hs))
    rw [he]
    exact (sequence first last hshared).step_of_query_instruction oracle
      (tape := tape) (answer := Sum.inl ∘ answer) Sum.inl_ne_inr
      (by simp [sequence, TM.phase1Wrap, hhalt, hs])

private theorem sequence_left_run {t : ℕ} {c d : Cfg (k + 2) first.machine.Q}
    (h : first.ReachesIn oracle t c d) :
    (sequence first last hshared).ReachesIn oracle t (TM.phase1Wrap first.machine last.machine c)
      (TM.phase1Wrap first.machine last.machine d) := by
  induction h with
  | zero => exact .zero
  | succ hstep _ ih => exact .succ (sequence_left_step first last hshared oracle hstep) ih

private theorem sequence_right_step {c d : Cfg (k + 2) last.machine.Q}
    (h : last.step oracle c = some d) :
    (sequence first last hshared).step oracle (TM.phase2Wrap first.machine last.machine c) =
      some (TM.phase2Wrap first.machine last.machine d) := by
  cases hs : last.queryAt c.state with
  | none =>
    have hs' : (sequence first last hshared).queryAt
        (TM.phase2Wrap first.machine last.machine c).state = none := by
      simp [sequence, TM.phase2Wrap, hs]
    exact ((sequence first last hshared).step_of_no_query oracle hs').trans
      (TM.seqTM_phase2_step first.machine last.machine
        ((last.step_of_no_query oracle hs).symm.trans h))
  | some call =>
    rcases call with ⟨tape, answer⟩
    have hhalt : c.state ≠ last.machine.qhalt := by
      intro hc
      rw [last.step_of_halted oracle hc] at h
      contradiction
    have he := Option.some.inj (h.symm.trans (last.step_of_query_instruction oracle hhalt hs))
    rw [he]
    exact (sequence first last hshared).step_of_query_instruction oracle
      (tape := tape) (answer := Sum.inr ∘ answer)
      (Sum.inr_injective.ne hhalt) (by simp [sequence, TM.phase2Wrap, hs])

private theorem sequence_right_run {t : ℕ} {c d : Cfg (k + 2) last.machine.Q}
    (h : last.ReachesIn oracle t c d) :
    (sequence first last hshared).ReachesIn oracle t (TM.phase2Wrap first.machine last.machine c)
      (TM.phase2Wrap first.machine last.machine d) := by
  induction h with
  | zero => exact .zero
  | succ hstep _ ih => exact .succ (sequence_right_step first last hshared oracle hstep) ih

/-- Join two verified runs using one ordinary transition between phases. -/
theorem sequence_reachesIn {t s : ℕ} {c d : Cfg (k + 2) first.machine.Q}
    (hfirst : first.ReachesIn oracle t c d) (hhalt : first.machine.halted d)
    {e : Cfg (k + 2) last.machine.Q}
    (hlast : last.ReachesIn oracle s (last.sequenceStart first d) e) :
    (sequence first last hshared).ReachesIn oracle (t + 1 + s)
      (TM.phase1Wrap first.machine last.machine c)
        (TM.phase2Wrap first.machine last.machine e) := by
  let all := sequence first last hshared
  have hq : all.queryAt (TM.phase1Wrap first.machine last.machine d).state = none := by
    simp [all, sequence, TM.phase1Wrap, hhalt]
  have hnext : all.step oracle (TM.phase1Wrap first.machine last.machine d) =
      some (TM.phase2Wrap first.machine last.machine (last.sequenceStart first d)) :=
    (all.step_of_no_query oracle hq).trans
      (TM.seqTM_transition_step first.machine last.machine hhalt)
  exact all.reachesIn_trans oracle
    (all.reachesIn_trans oracle (sequence_left_run first last hshared oracle hfirst)
      (all.reachesIn_single oracle hnext)) (sequence_right_run first last hshared oracle hlast)

end TimedOracleMachine
end RelativizedClasses
