import Complexitylib.Models.TuringMachine.Combinators.Internal.Window
import Complexitylib.Models.TuringMachine.Subroutines

/-! # Input rewinding preserves the workspace window -/

namespace RelativizedClasses

open Complexity Complexity.TM

private theorem idleHead_bounded (tape : Tape) (bound : ℕ) (positive : 1 ≤ bound)
    (invariant : tape.StartInvariant) (fits : tape.head ≤ bound) :
    (tape.move (idleDir tape.read)).head ≤ bound := by
  by_cases marker : tape.read = Γ.start
  · have atZero : tape.head = 0 := by
      by_contra hn
      exact (invariant.read_ne_start (by omega)) marker
    simpa [idleDir, marker, Tape.move, atZero] using positive
  · simpa [idleDir, marker, Tape.move] using fits

private theorem writeIdleHead_bounded (tape : Tape) (symbol : Γ) (bound : ℕ)
    (positive : 1 ≤ bound) (invariant : tape.StartInvariant) (fits : tape.head ≤ bound) :
    (tape.writeAndMove symbol (idleDir tape.read)).head ≤ bound := by
  have idle := idleHead_bounded tape bound positive invariant fits
  unfold Tape.writeAndMove
  cases dir : idleDir tape.read <;> simpa only [dir, Tape.move, Tape.write_head] using idle

/-- Rewinding a large read-only input needs no additional work-tape space. -/
theorem rewindInputTM_respectsWindow {k inputLength space : ℕ} (positive : 1 ≤ space) :
    (rewindInputTM (n := k)).RespectsWindow inputLength space := by
  intro before after fits invariant step
  have workBound (i : Fin k) (symbol : Γ) :
      ((before.work i).writeAndMove symbol (idleDir (before.work i).read)).head ≤ space :=
    writeIdleHead_bounded _ _ _ positive (invariant.2.1 i) (fits.1.1 i)
  have outBound (symbol : Γ) :
      (before.output.writeAndMove symbol (idleDir before.output.read)).head ≤ space + 1 :=
    writeIdleHead_bounded _ _ _ (by omega) invariant.2.2 fits.2
  cases state : before.state with
  | moveLeft =>
    by_cases marker : before.input.read = Γ.start
    · have atZero : before.input.head = 0 := by
        by_contra h
        exact (invariant.1.read_ne_start (by omega)) marker
      simp [TM.step, rewindInputTM, state, marker] at step
      rw [← Option.some.inj step]
      refine ⟨⟨fun i => workBound i _, ?_⟩, outBound _⟩
      simp [Tape.move, atZero]
    · simp [TM.step, rewindInputTM, state, marker, TM.moveLeftDir] at step
      rw [← Option.some.inj step]
      refine ⟨⟨fun i => workBound i _, ?_⟩, outBound _⟩
      change before.input.head - 1 ≤ inputLength + space + 1
      exact (Nat.sub_le _ _).trans fits.1.2
  | moveRight =>
    simp [TM.step, rewindInputTM, state] at step
    rw [← Option.some.inj step]
    exact ⟨⟨fun i => workBound i _, idleHead_bounded _ _ (by omega) invariant.1 fits.1.2⟩,
      outBound _⟩
  | done => simp [TM.step, rewindInputTM, state] at step

end RelativizedClasses
