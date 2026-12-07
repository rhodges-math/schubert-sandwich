import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RegisterDiscipline
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.BoundedApplyFrame

/-! # Preserving tape boundaries through a complete workspace-bounded run -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- The run never changes a work-tape cell beyond its head bound. -/
theorem WorkspaceBetween.registersFit {n inputLength cap : ℕ} {machine : TM n}
    {first last : MachineTapes n} (run : WorkspaceBetween machine first last inputLength cap)
    (firstFit : first.RegistersFit cap) :
    last.RegistersFit cap := by
  obtain ⟨time, timed⟩ := run.2
  have visited := TM.reaches_of_reachesIn timed
  intro i
  refine ⟨(run.1 _ visited).1.1 i, fun j beyond => ?_⟩
  have same := work_cells_outside_window visited run.1 i beyond
  change (last.work i).cells j = (first.work i).cells j at same
  exact same.trans ((firstFit i).2 j beyond)

/-- A machine cannot write its left-end markers into the data cells. -/
theorem WorkspaceBetween.markers {n inputLength cap : ℕ} {machine : TM n}
    {first last : MachineTapes n} (run : WorkspaceBetween machine first last inputLength cap)
    (firstMarkers : first.Markers) :
    last.Markers := by
  obtain ⟨time, timed⟩ := run.2
  exact reachesIn_startInvariant timed firstMarkers.1 firstMarkers.2.1 firstMarkers.2.2

/-- A fully parked no-op has exactly one step and stays within its starting workspace. -/
theorem parkedSkip_between {n inputLength cap : ℕ} (tapes : MachineTapes n)
    (parked : tapes.Parked)
    (fits : (tapes.atState (skipTM (n := n)).qstart).WithinDecisionSpace inputLength cap) :
    WorkspaceBetween skipTM tapes tapes inputLength cap := by
  have step : (skipTM (n := n)).step (tapes.atState skipTM.qstart) =
      some (tapes.atState skipTM.qhalt) := by
    simp [skipTM, TM.step, MachineTapes.atState, parked.1.move_idle]
    exact ⟨funext fun i => (parked.2.1 i).writeAndMove_readBack_idle,
      parked.2.2.writeAndMove_readBack_idle⟩
  have run := TM.reachesIn.step step .zero
  refine ⟨?_, 1, run⟩
  intro cfg reached
  obtain ⟨time, trace⟩ := (skipTM (n := n)).reaches_to_reachesIn reached
  have within : time ≤ 1 := (skipTM (n := n)).reachesIn_le_halt trace run rfl
  cases time with
  | zero => cases trace; exact fits
  | succ time =>
    have equal : time = 0 := by omega
    subst time
    obtain ⟨next, moved, same⟩ := TM.reachesIn_succ_iff.mp trace
    have eq := Option.some.inj (moved.symm.trans step)
    rw [← (TM.reachesIn_zero_iff.mp same), eq]
    exact fits

end RelativizedClasses
