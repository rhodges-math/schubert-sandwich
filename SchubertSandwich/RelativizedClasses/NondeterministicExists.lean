import SchubertSandwich.RelativizedClasses.NondeterministicHoare

/-!
# Existential paths through successive phases

Two chosen halting paths combine into a chosen path of the sequential nondeterministic machine.
The second phase starts after the first phase's least halt time, with the same tape boundary.
-/

namespace RelativizedClasses

open Complexity
open Complexity.TM

/-- Chosen halting paths compose within the sum of their bounds and one boundary transition. -/
theorem sequenceMachine_exists_path {n : ℕ} (first second : NTM n)
    (firstBound secondBound : ℕ) (firstChoices secondChoices : ℕ → Bool)
    (start : Cfg n first.Q)
    (hfirst : first.halted (first.trace firstBound (fun i => firstChoices i.val) start))
    (hsecond : second.halted (second.trace secondBound (fun i => secondChoices i.val)
      { state := second.qstart,
        input := transitionInput
          (first.trace firstBound (fun i => firstChoices i.val) start).input,
        work := fun j => transitionTape
          ((first.trace firstBound (fun i => firstChoices i.val) start).work j),
        output := transitionTape
          (first.trace firstBound (fun i => firstChoices i.val) start).output })) :
    ∃ choices : Fin (firstBound + 1 + secondBound) → Bool,
      (sequenceMachine first second).trace (firstBound + 1 + secondBound) choices
          (firstConfiguration first second start) =
        secondConfiguration first second
          (second.trace secondBound (fun i => secondChoices i.val)
            { state := second.qstart,
              input := transitionInput
                (first.trace firstBound (fun i => firstChoices i.val) start).input,
              work := fun j => transitionTape
                ((first.trace firstBound (fun i => firstChoices i.val) start).work j),
              output := transitionTape
                (first.trace firstBound (fun i => firstChoices i.val) start).output }) := by
  classical
  have hexists : ∃ steps : ℕ, steps ≤ firstBound ∧
      first.halted (first.trace steps (fun i => firstChoices i.val) start) :=
    ⟨firstBound, le_rfl, hfirst⟩
  let stop := Nat.find hexists
  have hstop : stop ≤ firstBound ∧
      first.halted (first.trace stop (fun i => firstChoices i.val) start) :=
    Nat.find_spec hexists
  have hbefore : ∀ steps < stop,
      ¬first.halted (first.trace steps (fun i => firstChoices i.val) start) := by
    intro steps hsteps hhalt
    exact Nat.find_min hexists hsteps ⟨(Nat.le_of_lt hsteps).trans hstop.1, hhalt⟩
  let schedule : ℕ → Bool := fun i =>
    if i < stop then firstChoices i else secondChoices (i - (stop + 1))
  have hprefix : ∀ steps ≤ stop,
      first.trace steps (fun i => schedule i.val) start =
        first.trace steps (fun i => firstChoices i.val) start := by
    intro steps hsteps
    congr 1
    funext i
    simp only [schedule, show i.val < stop by omega, ↓reduceIte]
  have hfrozen : first.trace firstBound (fun i => firstChoices i.val) start =
      first.trace stop (fun i => firstChoices i.val) start :=
    first.trace_mono hstop.1 (fun _ => rfl) hstop.2
  let reached := first.trace firstBound (fun i => firstChoices i.val) start
  let secondStart : Cfg n second.Q :=
    { state := second.qstart, input := transitionInput reached.input,
      work := fun j => transitionTape (reached.work j), output := transitionTape reached.output }
  let finish := second.trace secondBound (fun i => secondChoices i.val) secondStart
  have hphase : (sequenceMachine first second).trace stop (fun i => schedule i.val)
      (firstConfiguration first second start) = firstConfiguration first second reached := by
    rw [sequence_trace_first first second stop schedule start (by
      intro steps hsteps
      rw [hprefix steps (by omega)]
      exact hbefore steps hsteps), hprefix stop le_rfl, ← hfrozen]
  have hboundary : (sequenceMachine first second).trace 1
      (fun i => schedule (stop + i.val)) (firstConfiguration first second reached) =
        secondConfiguration first second secondStart :=
    sequence_trace_transition first second _ reached hfirst
  have htail : (fun i : Fin secondBound => schedule (stop + 1 + i.val)) =
      (fun i : Fin secondBound => secondChoices i.val) := by
    funext i
    simp only [schedule, show ¬stop + 1 + i.val < stop by omega, ↓reduceIte]
    congr 1
    omega
  have hshort : (sequenceMachine first second).trace (stop + 1 + secondBound)
      (fun i => schedule i.val) (firstConfiguration first second start) =
        secondConfiguration first second finish := by
    rw [NTM.trace_add_fun, NTM.trace_add_fun, hphase, hboundary,
      sequence_trace_second, htail]
  have hhalt : (sequenceMachine first second).halted
      ((sequenceMachine first second).trace (stop + 1 + secondBound)
        (fun i => schedule i.val) (firstConfiguration first second start)) := by
    rw [hshort]
    exact (sequence_halted_second first second finish).mpr hsecond
  refine ⟨fun i => schedule i.val, ?_⟩
  exact ((sequenceMachine first second).trace_mono
    (show stop + 1 + secondBound ≤ firstBound + 1 + secondBound by omega)
    (fun _ => rfl) hhalt).trans hshort

end RelativizedClasses
