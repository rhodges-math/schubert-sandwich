import SchubertSandwich.RelativizedClasses.TimedOracleMachine
import Complexitylib.Models.TuringMachine.Combinators.Internal.Generic
import Mathlib.Data.Fintype.Option

/-! # Starting an oracle subroutine from parked work tapes

A prepared call enters with its internal work tapes at cell one. One
ordinary step moves those heads to their initial markers before the
source oracle program begins.
-/

noncomputable section
namespace RelativizedClasses.TimedOracleMachine

open Complexity
open scoped Classical

variable {k : ℕ}

private def enteringMachine (M : TM (k + 2)) : TM (k + 2) := by
  letI := M.finQ
  letI := M.decEq
  refine
    { Q := Option M.Q
      qstart := none
      qhalt := some M.qhalt
      δ := fun state i w o => match state with
        | none =>
          (some M.qstart, fun j => TM.readBackWrite (w j), TM.readBackWrite o,
            TM.idleDir i, fun j => TM.moveLeftDir (w j), TM.idleDir o)
        | some q =>
          let r := M.δ q i w o
          (some r.1, r.2)
      δ_right_of_start := ?_ }
  intro state i w o
  cases state with
  | none =>
    exact ⟨TM.idleDir_right_of_start, fun _ => TM.moveLeftDir_right_of_start,
      TM.idleDir_right_of_start⟩
  | some q => exact M.δ_right_of_start q i w o

private def enteringQueries (body : TimedOracleMachine k) (state : Option body.machine.Q) :
    Option (Fin (k + 2) × (Bool → Option body.machine.Q)) :=
  match state with
  | none => none
  | some q => (body.queryAt q).map fun call => (call.1, some ∘ call.2)

/-- Add a prelude that starts the prepared work tapes one cell to the left. -/
def enterFromParked (body : TimedOracleMachine k) : TimedOracleMachine k where
  machine := enteringMachine body.machine
  adviceTape := body.adviceTape
  queryAt := enteringQueries body
  queryTape_ne_adviceTape := by
    rintro (_ | q) call hcall heq
    · contradiction
    · change (body.queryAt q).map (fun c => (c.1, some ∘ c.2)) = some call at hcall
      cases h : body.queryAt q with
      | none => simp [h] at hcall
      | some c =>
        simp only [h, Option.map_some] at hcall
        have hc : (c.1, some ∘ c.2) = call := Option.some.inj hcall
        exact body.queryTape_ne_adviceTape q c h ((congrArg Prod.fst hc).trans heq)

/-- Embed a source configuration after the prelude. -/
def afterEntry (body : TimedOracleMachine k) (c : Cfg (k + 2) body.machine.Q) :
    Cfg (k + 2) body.enterFromParked.machine.Q :=
  ⟨some c.state, c.input, c.work, c.output⟩

/-- The prelude configuration parks each internal work head one position to the right. -/
def parkedEntry (body : TimedOracleMachine k) (c : Cfg (k + 2) body.machine.Q) :
    Cfg (k + 2) body.enterFromParked.machine.Q :=
  ⟨none, c.input, fun i => (c.work i).move .right, c.output⟩

private theorem afterEntry_step (body : TimedOracleMachine k) (oracle : Language)
    {c d : Cfg (k + 2) body.machine.Q} (h : body.step oracle c = some d) :
    body.enterFromParked.step oracle (body.afterEntry c) = some (body.afterEntry d) := by
  have hhalt : c.state ≠ body.machine.qhalt := by
    intro he
    rw [body.step_of_halted oracle he] at h
    contradiction
  cases hq : body.queryAt c.state with
  | none =>
    have hs : body.enterFromParked.queryAt (body.afterEntry c).state = none := by
      simp only [enterFromParked, enteringQueries, afterEntry, hq, Option.map_none]
      rfl
    have ho := (body.step_of_no_query oracle hq).symm.trans h
    rw [body.enterFromParked.step_of_no_query oracle hs]
    simp only [TM.step, hhalt, ↓reduceIte, Option.some.injEq] at ho
    rw [← ho]
    simp [afterEntry, enterFromParked, enteringMachine, TM.step, hhalt]
  | some call =>
    rcases call with ⟨tape, answer⟩
    have hd := Option.some.inj (h.symm.trans (body.step_of_query_instruction oracle hhalt hq))
    rw [hd]
    exact body.enterFromParked.step_of_query_instruction oracle
      (tape := tape) (answer := some ∘ answer) (fun h => hhalt (Option.some.inj h))
      (by simp only [enterFromParked, enteringQueries, afterEntry, hq, Option.map_some]; rfl)

/-- The prelude preserves all subsequent source transitions. -/
theorem afterEntry_reachesIn (body : TimedOracleMachine k) (oracle : Language)
    {c d : Cfg (k + 2) body.machine.Q} {steps : ℕ} (h : body.ReachesIn oracle steps c d) :
    body.enterFromParked.ReachesIn oracle steps (body.afterEntry c) (body.afterEntry d) := by
  induction h with
  | zero => exact .zero
  | succ hs _ ih => exact .succ (afterEntry_step body oracle hs) ih

private theorem parkedEntry_step (body : TimedOracleMachine k) (oracle : Language)
    (c : Cfg (k + 2) body.machine.Q) (hs : c.state = body.machine.qstart)
    (hi : c.input.read ≠ Γ.start) (ho : c.output.read ≠ Γ.start)
    (hw : ∀ i, (c.work i).head = 0 ∧ (c.work i).StartInvariant) :
    body.enterFromParked.step oracle (body.parkedEntry c) = some (body.afterEntry c) := by
  have hq : body.enterFromParked.queryAt (body.parkedEntry c).state = none := rfl
  rw [body.enterFromParked.step_of_no_query oracle hq]
  have hh : (none : Option body.machine.Q) ≠ some body.machine.qhalt :=
    fun h => Option.some_ne_none _ h.symm
  simp only [TM.step, parkedEntry, enterFromParked, enteringMachine, hh, ↓reduceIte]
  change some { state := some body.machine.qstart
                input := TM.transitionInput c.input
                work := fun i =>
                  let t := (c.work i).move Dir3.right
                  t.writeAndMove (TM.readBackWrite t.read) (TM.moveLeftDir t.read)
                output := TM.transitionTape c.output } =
    some (body.afterEntry c)
  rw [TM.transitionInput_eq_self hi, TM.transitionTape_eq_self ho]
  refine congrArg some (Cfg.ext (congrArg some hs.symm) rfl ?_ rfl)
  funext i
  let t := c.work i
  have hhead : t.head = 0 := (hw i).1
  have hread : (t.move .right).read ≠ Γ.start := by
    change t.cells (t.head + 1) ≠ Γ.start
    exact (hw i).2.2 _ (by omega)
  change (t.move .right).writeAndMove (TM.readBackWrite (t.move .right).read)
    (TM.moveLeftDir (t.move .right).read) = t
  rw [TM.writeAndMove_readBack _ hread]
  simp only [TM.moveLeftDir, hread, ↓reduceIte]
  cases t
  simp [Tape.move]

/-- A run starting at the prepared work marker is recovered after one prelude step. -/
theorem enterFromParked_reachesIn (body : TimedOracleMachine k) (oracle : Language)
    {c d : Cfg (k + 2) body.machine.Q} {steps : ℕ}
    (h : body.ReachesIn oracle steps c d) (hs : c.state = body.machine.qstart)
    (hi : c.input.read ≠ Γ.start) (ho : c.output.read ≠ Γ.start)
    (hw : ∀ i, (c.work i).head = 0 ∧ (c.work i).StartInvariant) :
    body.enterFromParked.ReachesIn oracle (steps + 1) (body.parkedEntry c) (body.afterEntry d) :=
  .succ (parkedEntry_step body oracle c hs hi ho hw) (afterEntry_reachesIn body oracle h)

end RelativizedClasses.TimedOracleMachine
