import SchubertSandwich.RelativizedClasses.TimedOracleMachine
import Complexitylib.Models.TuringMachine.Combinators.Internal.Seq
import Mathlib.Data.Fintype.Option

/-! # Repeating timed oracle work until a work tape signals completion

After each run of the body, one ordinary transition tests the chosen work
head. A one halts the loop. Every other symbol restarts the body, leaving
the tape contents unchanged.
-/

noncomputable section
namespace RelativizedClasses.TimedOracleMachine

open Complexity
open scoped Classical

variable {k : ℕ}

private def repeatMachine (machine : TM (k + 2)) (checkTape : Fin (k + 2)) : TM (k + 2) := by
  letI := machine.finQ
  letI := machine.decEq
  refine
    { Q := Option machine.Q
      qstart := some machine.qstart
      qhalt := none
      δ := fun q i w o =>
        match q with
        | none => TM.allReadBack none i w o
        | some q => if q = machine.qhalt then
            TM.allReadBack (if w checkTape = Γ.one then none else some machine.qstart) i w o
          else let r := machine.δ q i w o
               (some r.1, r.2)
      δ_right_of_start := ?_ }
  rintro (_ | q) i w o
  · exact TM.rightOfStart_allReadBack ..
  · by_cases h : q = machine.qhalt
    · simpa only [h, ↓reduceIte, TM.allReadBack] using TM.rightOfStart_allReadBack i w o
    · simpa only [h, ↓reduceIte] using machine.δ_right_of_start q i w o

private def repeatQuery (body : TimedOracleMachine k) (q : Option body.machine.Q) :
    Option (Fin (k + 2) × (Bool → Option body.machine.Q)) :=
  match q with
  | none => none
  | some q => if q = body.machine.qhalt then none
      else (body.queryAt q).map fun q => (q.1, some ∘ q.2)

/-- Repeat the body, testing the designated work tape at the end of each iteration. -/
def repeatOnTape (body : TimedOracleMachine k) (checkTape : Fin (k + 2)) :
    TimedOracleMachine k where
  machine := repeatMachine body.machine checkTape
  adviceTape := body.adviceTape
  queryAt := repeatQuery body
  queryTape_ne_adviceTape := by
    change ∀ q : Option body.machine.Q, ∀ call, repeatQuery body q = some call →
      call.1 ≠ body.adviceTape
    rintro (_ | q) call hcall heq
    · contradiction
    · by_cases hq : q = body.machine.qhalt
      · simp [repeatQuery, hq] at hcall
      · cases h : body.queryAt q with
        | none => simp [repeatQuery, hq, h] at hcall
        | some c =>
          simp only [repeatQuery, hq, ↓reduceIte, h, Option.map_some, Option.some.injEq] at hcall
          exact body.queryTape_ne_adviceTape q c h ((congrArg Prod.fst hcall).trans heq)

/-- View a body configuration as a configuration of the loop. -/
def repeatWrap (body : TimedOracleMachine k) (checkTape : Fin (k + 2))
    (c : Cfg (k + 2) body.machine.Q) :
    Cfg (k + 2) (body.repeatOnTape checkTape).machine.Q :=
  ⟨some c.state, c.input, c.work, c.output⟩

/-- The body restarts with the ordinary phase-boundary tape transformation. -/
def repeatStart (body : TimedOracleMachine k) (c : Cfg (k + 2) body.machine.Q) :
    Cfg (k + 2) body.machine.Q :=
  ⟨body.machine.qstart, TM.transitionInput c.input, fun i => TM.transitionTape (c.work i),
    TM.transitionTape c.output⟩

variable (body : TimedOracleMachine k) (checkTape : Fin (k + 2)) (oracle : Language)

private theorem repeatOnTape_step {c d : Cfg (k + 2) body.machine.Q}
    (h : body.step oracle c = some d) :
    (body.repeatOnTape checkTape).step oracle (body.repeatWrap checkTape c) =
      some (body.repeatWrap checkTape d) := by
  have hhalt : c.state ≠ body.machine.qhalt := by
    intro hc
    rw [body.step_of_halted oracle hc] at h
    contradiction
  cases hq : body.queryAt c.state with
  | none =>
    have ho := (body.step_of_no_query oracle hq).symm.trans h
    have hn : (body.repeatOnTape checkTape).queryAt (body.repeatWrap checkTape c).state = none := by
      simp [repeatOnTape, repeatQuery, repeatWrap, hhalt, hq]
      rfl
    rw [(body.repeatOnTape checkTape).step_of_no_query oracle hn]
    simp only [TM.step, hhalt, ↓reduceIte, Option.some.injEq] at ho
    rw [← ho]
    simp [TM.step, repeatWrap, repeatOnTape, repeatMachine, hhalt]
  | some call =>
    rcases call with ⟨tape, answer⟩
    have he := Option.some.inj (h.symm.trans (body.step_of_query_instruction oracle hhalt hq))
    rw [he]
    exact (body.repeatOnTape checkTape).step_of_query_instruction oracle
      (tape := tape) (answer := some ∘ answer) (Option.some_ne_none _)
      (by simp [repeatOnTape, repeatQuery, repeatWrap, hhalt, hq]; rfl)

/-- Every finite run of the body lifts to the loop with the same step count. -/
theorem repeatOnTape_reachesIn {t : ℕ} {c d : Cfg (k + 2) body.machine.Q}
    (h : body.ReachesIn oracle t c d) :
    (body.repeatOnTape checkTape).ReachesIn oracle t (body.repeatWrap checkTape c)
      (body.repeatWrap checkTape d) := by
  induction h with
  | zero => exact .zero
  | succ hstep _ ih => exact .succ (repeatOnTape_step body checkTape oracle hstep) ih

private def repeatExit (body : TimedOracleMachine k) (checkTape : Fin (k + 2))
    (c : Cfg (k + 2) body.machine.Q) (state : Option body.machine.Q) :
    Cfg (k + 2) (body.repeatOnTape checkTape).machine.Q :=
  ⟨state, (body.repeatStart c).input, (body.repeatStart c).work, (body.repeatStart c).output⟩

private theorem repeatOnTape_boundary (c : Cfg (k + 2) body.machine.Q)
  (hc : body.machine.halted c) :
    (body.repeatOnTape checkTape).step oracle (body.repeatWrap checkTape c) =
      some (repeatExit body checkTape c
        (if (c.work checkTape).read = Γ.one then none else some body.machine.qstart)) := by
  have hq : (body.repeatOnTape checkTape).queryAt (body.repeatWrap checkTape c).state = none := by
    simp [repeatOnTape, repeatQuery, repeatWrap, hc]
    rfl
  rw [(body.repeatOnTape checkTape).step_of_no_query oracle hq]
  simp [TM.step, repeatOnTape, repeatWrap, repeatMachine, repeatStart, repeatExit,
    hc, TM.allReadBack, TM.transitionInput,
    TM.transitionTape]

/-- A body that has not written the stopping bit begins its next iteration after one step. -/
theorem repeatOnTape_continue {t : ℕ} {c d : Cfg (k + 2) body.machine.Q}
    (h : body.ReachesIn oracle t c d) (hh : body.machine.halted d)
    (hb : (d.work checkTape).read ≠ Γ.one) :
    (body.repeatOnTape checkTape).ReachesIn oracle (t + 1) (body.repeatWrap checkTape c)
      (body.repeatWrap checkTape (body.repeatStart d)) := by
  have hnext := repeatOnTape_boundary body checkTape oracle d hh
  rw [ite_eq_right hb] at hnext
  exact (body.repeatOnTape checkTape).reachesIn_trans oracle
    (repeatOnTape_reachesIn body checkTape oracle h)
    ((body.repeatOnTape checkTape).reachesIn_single oracle hnext)

/-- A body that has written the stopping bit halts the loop after one step. -/
theorem repeatOnTape_finish {t : ℕ} {c d : Cfg (k + 2) body.machine.Q}
    (h : body.ReachesIn oracle t c d) (hh : body.machine.halted d)
    (hb : (d.work checkTape).read = Γ.one) :
    ∃ last, (body.repeatOnTape checkTape).ReachesIn oracle (t + 1)
      (body.repeatWrap checkTape c) last ∧
      (body.repeatOnTape checkTape).machine.halted last ∧
      last.work = (body.repeatStart d).work ∧ last.output = (body.repeatStart d).output := by
  have hnext := repeatOnTape_boundary body checkTape oracle d hh
  rw [ite_eq_left hb] at hnext
  exact ⟨_, (body.repeatOnTape checkTape).reachesIn_trans oracle
    (repeatOnTape_reachesIn body checkTape oracle h)
    ((body.repeatOnTape checkTape).reachesIn_single oracle hnext), rfl, rfl, rfl⟩

end RelativizedClasses.TimedOracleMachine
