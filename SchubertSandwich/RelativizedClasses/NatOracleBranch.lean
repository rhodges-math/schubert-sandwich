import SchubertSandwich.RelativizedClasses.NatOracleMachine
import Complexitylib.Models.TuringMachine.Combinators

/-! # A finite-control branch driven by one membership query -/

namespace RelativizedClasses

open Complexity Complexity.TM

variable {k : ℕ}

/-- Run a preparation routine, query the address on a work tape, then start the selected
continuation on the same tapes. The preparation's halt state is the query state. -/
abbrev NatOracleMachine.queryBranch (prepare yes no : TM k) (tape : Fin k) : NatOracleMachine k
  where
  program := ifTM prepare yes no
  queryTape := tape
  queryState state := match state with
    | .inl q => decide (q = prepare.qhalt)
    | .inr _ => false
  afterQuery _ answer :=
    if answer then .inr (.inr (.inl yes.qstart)) else .inr (.inr (.inr no.qstart))

/-- Relabel the control state while preserving the entire tape configuration. -/
def relabelCfg {Q R : Type} (label : Q → R) (c : Cfg k Q) : Cfg k R :=
  ⟨label c.state, c.input, c.work, c.output⟩

/-- Embed either continuation's configuration into the combined machine. -/
def NatOracleMachine.branchCfg (prepare yes no : TM k) (answer : Bool) :
    Cfg k (if answer then yes else no).Q → Cfg k (ifTM prepare yes no).Q :=
  match answer with
  | true => relabelCfg (fun q => .inr (.inr (.inl q)))
  | false => relabelCfg (fun q => .inr (.inr (.inr q)))

/-- Once the answer is given, the selected continuation runs without further queries. -/
theorem NatOracleMachine.queryBranch_continueStep (prepare yes no : TM k) (tape : Fin k)
    (A : Set ℕ) (answer : Bool) (c c' : Cfg k (if answer then yes else no).Q)
    (run : (if answer then yes else no).step c = some c') :
    (queryBranch prepare yes no tape).step A (branchCfg prepare yes no answer c) =
      some (branchCfg prepare yes no answer c') := by
  classical
  cases answer
  · change no.step c = some c' at run
    have alive : c.state ≠ no.qhalt := by
      intro h
      simp only [TM.step, ite_eq_left h] at run
      cases run
    have step := congrArg (Option.map (branchCfg prepare yes no false)) run
    simp only [TM.step, ite_eq_right alive, Option.map_some] at step
    rw [← step]
    simp [NatOracleMachine.step, queryBranch, branchCfg, ifTM, relabelCfg, TM.step, alive]
  · change yes.step c = some c' at run
    have alive : c.state ≠ yes.qhalt := by
      intro h
      simp only [TM.step, ite_eq_left h] at run
      cases run
    have step := congrArg (Option.map (branchCfg prepare yes no true)) run
    simp only [TM.step, ite_eq_right alive, Option.map_some] at step
    rw [← step]
    simp [NatOracleMachine.step, queryBranch, branchCfg, ifTM, relabelCfg, TM.step, alive]

end RelativizedClasses
