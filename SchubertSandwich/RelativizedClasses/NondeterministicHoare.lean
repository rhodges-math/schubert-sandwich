import SchubertSandwich.RelativizedClasses.NondeterministicTrace

/-!
# Time contracts for nondeterministic sequential execution

Every first-phase path has a least halt time within its bound. Splitting the global choice
stream there and applying the second contract proves an all-path bound for the composite machine.
-/

namespace RelativizedClasses

open Complexity
open Complexity.TM

/-- Sequential all-path time contracts compose with one intervening tape-boundary transition. -/
theorem sequenceMachine_hoareTime {n : ℕ} (first second : NTM n)
    {pre mid mid' post : Complexity.TapePred n} {firstBound secondBound : ℕ}
    (hfirst : first.HoareTime pre mid firstBound)
    (hboundary : ∀ input work output, mid input work output →
      mid' (transitionInput input) (fun i => transitionTape (work i)) (transitionTape output))
    (hsecond : second.HoareTime mid' post secondBound) :
    (sequenceMachine first second).HoareTime pre post (firstBound + 1 + secondBound) := by
  classical
  intro input work output hpre choices
  let total := firstBound + 1 + secondBound
  let schedule : ℕ → Bool := fun index =>
    if h : index < total then choices ⟨index, h⟩ else false
  let start : Cfg n first.Q :=
    { state := first.qstart, input := input, work := work, output := output }
  have hfirstRun := hfirst input work output hpre (fun i => schedule i.val)
  have hexists : ∃ steps : ℕ, steps ≤ firstBound ∧
      first.halted (first.trace steps (fun i => schedule i.val) start) :=
    ⟨firstBound, le_rfl, hfirstRun.1⟩
  let stop := Nat.find hexists
  have hstop : stop ≤ firstBound ∧
      first.halted (first.trace stop (fun i => schedule i.val) start) := Nat.find_spec hexists
  have hbefore : ∀ steps < stop,
      ¬first.halted (first.trace steps (fun i => schedule i.val) start) := by
    intro steps hsteps hhalt
    exact Nat.find_min hexists hsteps ⟨(Nat.le_of_lt hsteps).trans hstop.1, hhalt⟩
  let reached := first.trace stop (fun i => schedule i.val) start
  have hfirstFrozen : first.trace firstBound (fun i => schedule i.val) start = reached :=
    first.trace_mono hstop.1 (fun _ => rfl) hstop.2
  have hmid : mid reached.input reached.work reached.output := by
    have h := hfirstRun.2
    change mid (first.trace firstBound (fun i => schedule i.val) start).input
      (first.trace firstBound (fun i => schedule i.val) start).work
      (first.trace firstBound (fun i => schedule i.val) start).output at h
    simpa only [hfirstFrozen] using h
  let secondStart : Cfg n second.Q :=
    { state := second.qstart, input := transitionInput reached.input,
      work := fun i => transitionTape (reached.work i), output := transitionTape reached.output }
  have hsecondRun := hsecond secondStart.input secondStart.work secondStart.output
    (hboundary reached.input reached.work reached.output hmid)
    (fun i => schedule (stop + 1 + i.val))
  let finish := second.trace secondBound (fun i => schedule (stop + 1 + i.val)) secondStart
  have hshortRun : (sequenceMachine first second).trace (stop + 1 + secondBound)
      (fun i => schedule i.val) (firstConfiguration first second start) =
        secondConfiguration first second finish := by
    rw [NTM.trace_add_fun, NTM.trace_add_fun]
    rw [sequence_trace_first first second stop schedule start hbefore]
    rw [sequence_trace_transition first second _ reached hstop.2]
    exact sequence_trace_second first second secondBound _ secondStart
  have hshortHalt : (sequenceMachine first second).halted
      ((sequenceMachine first second).trace (stop + 1 + secondBound)
        (fun i => schedule i.val) (firstConfiguration first second start)) := by
    rw [hshortRun]
    exact (sequence_halted_second first second finish).mpr hsecondRun.1
  have hsmall : stop + 1 + secondBound ≤ total := by dsimp only [total]; omega
  have hfinal : (sequenceMachine first second).trace total choices
      (firstConfiguration first second start) = secondConfiguration first second finish := by
    have hfrozen := (sequenceMachine first second).trace_mono hsmall
      (choices := fun i => schedule i.val) (choices' := choices)
      (c := firstConfiguration first second start) (by
        intro i
        simp only [schedule, show i.val < total by omega, ↓reduceDIte]) hshortHalt
    exact hfrozen.trans hshortRun
  change (sequenceMachine first second).halted
      ((sequenceMachine first second).trace total choices (firstConfiguration first second start)) ∧
    post ((sequenceMachine first second).trace total choices
      (firstConfiguration first second start)).input
      ((sequenceMachine first second).trace total choices
        (firstConfiguration first second start)).work
      ((sequenceMachine first second).trace total choices
        (firstConfiguration first second start)).output
  rw [hfinal]
  exact ⟨(sequence_halted_second first second finish).mpr hsecondRun.1, hsecondRun.2⟩

end RelativizedClasses
