import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.WorkTagMachine
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.MachineTapeBoundaries
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.WorkspaceLoop

/-! # Combining long subroutines behind a short work tag -/

namespace RelativizedClasses

open Complexity Complexity.TM

private theorem workTag_window {k : ℕ} {machine branch : TM k}
    {inputLength space time : ℕ} {first finish : Cfg k machine.Q}
    {branchFirst branchLast : Cfg k branch.Q} (wrap : Cfg k branch.Q → Cfg k machine.Q)
    (startFits : first.WithinDecisionSpace inputLength space)
    (start : machine.step first = some (wrap branchFirst))
    (branchRun : branch.reachesIn time branchFirst branchLast)
    (branchSafe : ∀ c, branch.reaches branchFirst c → c.WithinDecisionSpace inputLength space)
    (lift : ∀ {j c}, branch.reachesIn j branchFirst c →
      machine.reachesIn j (wrap branchFirst) (wrap c))
    (sameHeads : ∀ {c}, c.WithinDecisionSpace inputLength space →
      (wrap c).WithinDecisionSpace inputLength space)
    (whole : machine.reachesIn (1 + time + 1) first finish) (stop : machine.halted finish) :
    ∀ c, machine.reaches first c → c.WithinDecisionSpace inputLength (space + 1) := by
  intro c visited
  obtain ⟨steps, run⟩ := machine.reaches_to_reachesIn visited
  have short := machine.reachesIn_le_halt run whole stop
  cases steps with
  | zero =>
    cases run
    exact decisionWindow_mono startFits (by omega)
  | succ j =>
    by_cases internal : j ≤ time
    · have tail := reachesIn_prefix machine (TM.reachesIn.step start .zero) run (by omega)
      have tail' : machine.reachesIn j (wrap branchFirst) c := by
        simpa only [Nat.zero_add, Nat.add_sub_cancel] using tail
      obtain ⟨d, smallRun⟩ := reachesIn_earlier branchRun internal
      have matched := reachesIn_same_duration tail' (lift smallRun)
      rw [matched]
      exact decisionWindow_mono (sameHeads (branchSafe _ (TM.reaches_of_reachesIn smallRun)))
        (by omega)
    · have near := reachesIn_prefix machine
        (reachesIn_trans machine (TM.reachesIn.step start .zero) (lift branchRun)) run (by omega)
      have finalStep : machine.reachesIn 1 (wrap branchLast) c := by
        have once : j + 1 - (1 + time) = 1 := by omega
        rwa [once] at near
      have fit := sameHeads (branchSafe _ (TM.reaches_of_reachesIn branchRun))
      exact reaches_window_of_timed_finish fit finalStep
        (show machine.halted c from by
          have equal : j + 1 = 1 + time + 1 := by omega
          rw [equal] at run
          rw [reachesIn_same_duration run whole]
          exact stop) c (TM.reaches_of_reachesIn finalStep)

/-- The one branch of the readout tag allows unbounded running time in the selected subroutine. -/
theorem WorkspaceBetween.tag_one {k : ℕ} (tag : Fin k) (one zero : TM k)
    (first last : MachineTapes k) (inputLength space : ℕ)
    (markers : ∀ i, (first.work i).StartInvariant)
    (before : (first.atState (workTagTM tag one zero).qstart).WithinDecisionSpace inputLength space)
    (select : (first.work tag).read = Γ.one)
    (reached : WorkspaceBetween one
      ⟨transitionInput first.input,
        fun i => if i = tag then (first.work i).move .right else transitionTape (first.work i),
        transitionTape first.output⟩ last inputLength space) :
    WorkspaceBetween (workTagTM tag one zero) first last.advanceMarkers inputLength
      (space + 1) := by
  obtain ⟨time, run⟩ := reached.2
  have start := workTag_start tag one zero first.input first.output first.work markers
  rw [ite_eq_left select] at start
  have whole := workTagTM_one_run tag one zero first.input first.output first.work markers select
    run rfl
  have finish : (workTagTM tag one zero).halted (last.advanceMarkers.atState
      (workTagTM tag one zero).qhalt) := rfl
  refine ⟨workTag_window (workTagWrapOne tag one zero) before start run reached.1 ?_
      (fun h => h) whole finish, _, whole⟩
  intro j c tail
  exact reachesIn_map (tm' := workTagTM tag one zero) (workTagWrapOne tag one zero)
    (fun _ _ => workTagWrapOne_step tag one zero) tail

/-- The zero branch makes the same one-bit selection and keeps the same space discipline. -/
theorem WorkspaceBetween.tag_zero {k : ℕ} (tag : Fin k) (one zero : TM k)
    (first last : MachineTapes k) (inputLength space : ℕ)
    (markers : ∀ i, (first.work i).StartInvariant)
    (before : (first.atState (workTagTM tag one zero).qstart).WithinDecisionSpace inputLength space)
    (select : (first.work tag).read ≠ Γ.one)
    (reached : WorkspaceBetween zero
      ⟨transitionInput first.input,
        fun i => if i = tag then (first.work i).move .right else transitionTape (first.work i),
        transitionTape first.output⟩ last inputLength space) :
    WorkspaceBetween (workTagTM tag one zero) first last.advanceMarkers inputLength
      (space + 1) := by
  obtain ⟨time, run⟩ := reached.2
  have start := workTag_start tag one zero first.input first.output first.work markers
  rw [ite_eq_right select] at start
  have whole := workTagTM_zero_run tag one zero first.input first.output first.work markers select
    run rfl
  have finish : (workTagTM tag one zero).halted (last.advanceMarkers.atState
      (workTagTM tag one zero).qhalt) := rfl
  refine ⟨workTag_window (workTagWrapZero tag one zero) before start run reached.1 ?_
      (fun h => h) whole finish, _, whole⟩
  intro j c tail
  exact reachesIn_map (tm' := workTagTM tag one zero) (workTagWrapZero tag one zero)
    (fun _ _ => workTagWrapZero_step tag one zero) tail

end RelativizedClasses
