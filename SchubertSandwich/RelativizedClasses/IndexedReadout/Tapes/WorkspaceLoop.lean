import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.ComposeWorkspace
import SchubertSandwich.RelativizedClasses.CircuitIteration.LoopMachine
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.WindowedRounds

/-! # Repeating verified workspace-bounded register updates -/

namespace RelativizedClasses

open Complexity Complexity.TM CircuitIteration

/-- A run of a given length has a configuration at every earlier time. -/
theorem reachesIn_earlier {k : ℕ} {machine : TM k} {first last : Cfg k machine.Q}
    {whole part : ℕ} (run : machine.reachesIn whole first last) (shorter : part ≤ whole) :
    ∃ middle, machine.reachesIn part first middle := by
  induction run generalizing part with
  | zero =>
    obtain rfl : part = 0 := by omega
    exact ⟨_, .zero⟩
  | step firstStep rest ih =>
    cases part with
    | zero => exact ⟨_, .zero⟩
    | succ part =>
      obtain ⟨middle, next⟩ := ih (part := part) (by omega)
      exact ⟨middle, .step firstStep next⟩

/-- Two deterministic runs of the same duration have the same endpoint. -/
theorem reachesIn_same_duration {k : ℕ} {machine : TM k}
    {first left right : Cfg k machine.Q} {time : ℕ}
    (l : machine.reachesIn time first left) (r : machine.reachesIn time first right) :
    left = right := by
  induction l generalizing right with
  | zero => cases r; rfl
  | step firstStep later ih =>
    cases r with
    | step firstStep' later' =>
      have eq := Option.some.inj (firstStep.symm.trans firstStep')
      subst eq
      exact ih later'

private theorem parkedLoop_body_window {k inputLength space : ℕ} (body : TM k) (register : Fin k)
    {first last : Cfg k body.Q} {time part : ℕ}
    (full : body.reachesIn time first last)
    (safe : ∀ c, body.reaches first c → c.WithinDecisionSpace inputLength space)
    (shorter : part ≤ time) {c : Cfg k (parkedLoopTM body register).Q}
    (reached : (parkedLoopTM body register).reachesIn part (wrapBody body register first) c) :
    c.WithinDecisionSpace inputLength space := by
  obtain ⟨bodyMiddle, bodyRun⟩ := reachesIn_earlier full shorter
  have wrapped := parkedLoop_body_run body register bodyRun
  have same := reachesIn_same_duration reached wrapped
  rw [same]
  exact safe _ (TM.reaches_of_reachesIn bodyRun)

/-- A terminating sequence of register updates uses one round's workspace even if the rounds
have different running times. On its final word it returns the second bit as the verdict. -/
theorem parkedLoop_workspace {k : ℕ} (body : TM k) (register : Fin k)
    (input output : Tape) (work : ℕ → Fin k → Tape)
    (inputLength space last : ℕ)
    (inputParked : Parked input) (outputParked : Parked output) (outputAtOne : output.head = 1)
    (parked : ∀ j ≤ last + 1, ∀ i, Parked (work j i))
    (fits : ∀ j ≤ last + 1,
      (⟨body.qstart, input, work j, output⟩ : Cfg k body.Q).WithinDecisionSpace inputLength space)
    (updates : ∀ j ≤ last, ∃ time,
      body.reachesIn time ⟨body.qstart, input, work j, output⟩
        ⟨body.qhalt, input, work (j + 1), output⟩ ∧
      ∀ c, body.reaches ⟨body.qstart, input, work j, output⟩ c →
        c.WithinDecisionSpace inputLength space)
    (continues : ∀ j < last, (work (j + 1) register).read ≠ Γ.one)
    (answer : Bool) (flag : (work (last + 1) register).read = Γ.one)
    (flagAtOne : (work (last + 1) register).head = 1)
    (result : (work (last + 1) register).cells 2 = Γ.ofBool answer) :
    let machine := parkedLoopTM body register
    let start : Cfg k machine.Q := ⟨machine.qstart, input, work 0, output⟩
    (∀ c, machine.reaches start c → c.WithinDecisionSpace inputLength (space + 2)) ∧
    ∃ finish, machine.reaches start finish ∧ machine.halted finish ∧
      finish.output.cells 1 = Γ.ofBool answer := by
  let machine := parkedLoopTM body register
  let start (j : ℕ) : Cfg k machine.Q := ⟨machine.qstart, input, work j, output⟩
  let before (j : ℕ) : Cfg k body.Q := ⟨body.qstart, input, work j, output⟩
  let after (j : ℕ) : Cfg k body.Q := ⟨body.qhalt, input, work (j + 1), output⟩
  let safe (c : Cfg k machine.Q) := c.WithinDecisionSpace inputLength (space + 2)
  have hround (j : ℕ) (hj : j < last) : ∃ t, 0 < t ∧
      machine.reachesIn t (start j) (start (j + 1)) ∧
        ∀ c u, u ≤ t → machine.reachesIn u (start j) c → safe c := by
    obtain ⟨time, main, allowed⟩ := updates j hj.le
    have advance := parkedLoop_restart body register (c := after j) rfl inputParked
      (parked (j + 1) (by omega)) outputParked (continues j hj)
    have trace := parkedLoop_body_run body register main
    have both : machine.reachesIn (time + 1) (start j) (start (j + 1)) :=
      reachesIn_trans _ trace (.step advance .zero)
    refine ⟨time + 1, by omega, both, ?_⟩
    intro node part beforeEnd visited
    by_cases withinMain : part ≤ time
    · exact decisionWindow_mono (parkedLoop_body_window body register main allowed
        withinMain visited) (by omega)
    · obtain equal : part = time + 1 := by omega
      subst part
      have eq := reachesIn_same_duration visited both
      rw [eq]
      exact decisionWindow_mono (fits (j + 1) (by omega)) (by omega)
  obtain ⟨time, main, allowed⟩ := updates last le_rfl
  obtain ⟨finish, exit, halt, verdict⟩ := parkedLoop_finish body register (c := after last) rfl
    inputParked (parked (last + 1) le_rfl) outputParked flagAtOne outputAtOne flag answer result
  have trace : machine.reachesIn time (start last) (wrapBody body register (after last)) :=
    parkedLoop_body_run body register main
  have finalTrace := reachesIn_trans machine trace exit
  have finalSafe : ∀ c part, part ≤ time + 2 → machine.reachesIn part (start last) c → safe c := by
    intro node part beforeEnd visited
    by_cases withinMain : part ≤ time
    · exact decisionWindow_mono (parkedLoop_body_window body register main allowed
        withinMain visited) (by omega)
    · have near := reachesIn_prefix machine trace visited (by omega)
      have seam : (wrapBody body register (after last)).WithinDecisionSpace inputLength space :=
        fits (last + 1) le_rfl
      exact reaches_window_of_timed_finish seam exit halt node
        (TM.reaches_of_reachesIn near)
  have allowedFromStart := invariant_of_windowed_rounds machine start last safe hround
    ⟨finish, time + 2, finalTrace, halt, finalSafe⟩ 0 (by omega)
  have reachAll : ∀ j ≤ last, machine.reaches (start 0) (start j) := by
    intro j
    induction j with
    | zero => exact fun _ => Relation.ReflTransGen.refl
    | succ j ih =>
      intro bound
      obtain ⟨spent, _, next, _⟩ := hround j (by omega)
      exact (ih (by omega)).trans (TM.reaches_of_reachesIn next)
  exact ⟨allowedFromStart, finish,
    (reachAll last le_rfl).trans (TM.reaches_of_reachesIn finalTrace), halt, verdict⟩

end RelativizedClasses
