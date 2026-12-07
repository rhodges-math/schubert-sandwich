import SchubertSandwich.RelativizedClasses.NondeterministicSequence
import Complexitylib.Models.TuringMachine.Combinators.Internal.Generic

/-!
# Traces across nondeterministic phase boundaries

Before the first phase halts, its state embedding preserves every transition. One further
transition starts the second machine with the same tape cells and the prescribed boundary heads.
-/

namespace RelativizedClasses

open Complexity
open Complexity.TM

/-- A first-phase trace is preserved up to, and including, its first halted configuration. -/
theorem sequence_trace_first {n : ℕ} (first second : NTM n) (steps : ℕ)
    (choices : ℕ → Bool) (c : Cfg n first.Q)
    (hbefore : ∀ time < steps,
      ¬first.halted (first.trace time (fun i => choices i.val) c)) :
    (sequenceMachine first second).trace steps (fun i => choices i.val)
      (firstConfiguration first second c) =
      firstConfiguration first second (first.trace steps (fun i => choices i.val) c) := by
  induction steps generalizing choices c with
  | zero => rfl
  | succ steps ih =>
      have hstart : c.state ≠ first.qhalt := hbefore 0 (by omega)
      let next := first.trace 1 (fun _ => choices 0) c
      have htail : ∀ time < steps,
          ¬first.halted (first.trace time (fun i => choices (i.val + 1)) next) := by
        intro time htime
        have hsplit := NTM.trace_succ first time (fun i => choices i.val) c
        change first.trace (time + 1) (fun i => choices i.val) c =
          first.trace time (fun i => choices (i.val + 1)) next at hsplit
        rw [← hsplit]
        exact hbefore (time + 1) (by omega)
      calc
        (sequenceMachine first second).trace (steps + 1) (fun i => choices i.val)
            (firstConfiguration first second c) =
          (sequenceMachine first second).trace steps (fun i => choices (i.val + 1))
            (firstConfiguration first second next) := by
              rw [NTM.trace_succ, sequence_trace_one_first first second _ c hstart]
        _ = firstConfiguration first second
            (first.trace steps (fun i => choices (i.val + 1)) next) :=
          ih (fun index => choices (index + 1)) next htail
        _ = firstConfiguration first second
            (first.trace (steps + 1) (fun i => choices i.val) c) :=
          congrArg (firstConfiguration first second)
            (NTM.trace_succ first steps (fun i => choices i.val) c).symm

/-- A halted first phase starts the second phase after one cell-preserving boundary step. -/
theorem sequence_trace_transition {n : ℕ} (first second : NTM n)
    (choice : Fin 1 → Bool) (c : Cfg n first.Q) (hhalt : first.halted c) :
    (sequenceMachine first second).trace 1 choice (firstConfiguration first second c) =
      secondConfiguration first second
        { state := second.qstart, input := transitionInput c.input,
          work := fun i => transitionTape (c.work i), output := transitionTape c.output } := by
  change c.state = first.qhalt at hhalt
  simp [NTM.trace, sequenceMachine, firstConfiguration, secondConfiguration,
    hhalt, transitionInput, transitionTape]

/-- A second-phase configuration halts exactly when the original second machine halts. -/
theorem sequence_halted_second {n : ℕ} (first second : NTM n) (c : Cfg n second.Q) :
    (sequenceMachine first second).halted (secondConfiguration first second c) ↔
      second.halted c := by
  simp only [NTM.halted, Cfg.isHalted, sequenceMachine, secondConfiguration, Sum.inr.injEq]

end RelativizedClasses
