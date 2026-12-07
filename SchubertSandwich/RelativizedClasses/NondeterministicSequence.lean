import Complexitylib.Models.TuringMachine.ChoiceTape
import Complexitylib.Models.TuringMachine.Hoare.Defs
import Complexitylib.Models.TuringMachine.Internal

/-!
# Sequential nondeterministic phases

The first phase hands its tapes to the second phase after one transition preserving their cells.
State embeddings identify the deterministic phase boundary and the subsequent nondeterministic run.
-/

namespace RelativizedClasses

open Complexity
open Complexity.TM

/-- Run two nondeterministic machines successively on the same tape bank. -/
def sequenceMachine {n : ℕ} (first second : NTM n) : NTM n where
  Q := first.Q ⊕ second.Q
  qstart := .inl first.qstart
  qhalt := .inr second.qhalt
  δ := fun choice state input work output =>
    match state with
    | .inl q =>
        if q = first.qhalt then
          (.inr second.qstart, fun i => readBackWrite (work i), readBackWrite output,
            idleDir input, fun i => idleDir (work i), idleDir output)
        else
          let result := first.δ choice q input work output
          (.inl result.1, result.2)
    | .inr q =>
        let result := second.δ choice q input work output
        (.inr result.1, result.2)
  δ_right_of_start := by
    intro choice state input work output
    cases state with
    | inl q =>
        dsimp only
        split
        · exact ⟨idleDir_right_of_start, fun _ => idleDir_right_of_start,
            idleDir_right_of_start⟩
        · exact first.δ_right_of_start choice q input work output
    | inr q => exact second.δ_right_of_start choice q input work output

/-- Embed a configuration in the first phase of sequential execution. -/
def firstConfiguration {n : ℕ} (first second : NTM n) (c : Cfg n first.Q) :
    Cfg n (sequenceMachine first second).Q :=
  { state := .inl c.state, input := c.input, work := c.work, output := c.output }

/-- Embed a configuration in the second phase of sequential execution. -/
def secondConfiguration {n : ℕ} (first second : NTM n) (c : Cfg n second.Q) :
    Cfg n (sequenceMachine first second).Q :=
  { state := .inr c.state, input := c.input, work := c.work, output := c.output }

/-- A step wholly within the second phase is exactly a step of the second machine. -/
theorem sequence_trace_one_second {n : ℕ} (first second : NTM n)
    (choice : Fin 1 → Bool) (c : Cfg n second.Q) :
    (sequenceMachine first second).trace 1 choice (secondConfiguration first second c) =
      secondConfiguration first second (second.trace 1 choice c) := by
  by_cases h : c.state = second.qhalt <;>
    simp [NTM.trace, sequenceMachine, secondConfiguration, h]

/-- Every second-phase trace agrees exactly with the original second machine, including halting. -/
theorem sequence_trace_second {n : ℕ} (first second : NTM n) (rounds : ℕ)
    (choices : Fin rounds → Bool) (c : Cfg n second.Q) :
    (sequenceMachine first second).trace rounds choices (secondConfiguration first second c) =
      secondConfiguration first second (second.trace rounds choices c) := by
  induction rounds generalizing c with
  | zero => rfl
  | succ rounds ih =>
      rw [NTM.trace_succ, sequence_trace_one_second, ih]
      exact congrArg (secondConfiguration first second)
        (NTM.trace_succ second rounds choices c).symm

/-- Before the first machine halts, a sequential step preserves its first-phase embedding. -/
theorem sequence_trace_one_first {n : ℕ} (first second : NTM n)
    (choice : Fin 1 → Bool) (c : Cfg n first.Q) (h : c.state ≠ first.qhalt) :
    (sequenceMachine first second).trace 1 choice (firstConfiguration first second c) =
      firstConfiguration first second (first.trace 1 choice c) := by
  simp [NTM.trace, sequenceMachine, firstConfiguration, h]

end RelativizedClasses
