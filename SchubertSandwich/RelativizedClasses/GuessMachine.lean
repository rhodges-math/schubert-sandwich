import SchubertSandwich.RelativizedClasses.GuessTape
import SchubertSandwich.RelativizedClasses.NondeterministicHoare

/-!
# Bounded nondeterministic witness generation

A unary counter supplies one transition for each witness bit. Each transition consumes one counter
mark and writes the current nondeterministic choice to the witness tape.
-/

namespace RelativizedClasses

open Complexity
open Complexity.TM

/-- Generate witness bits until the counter tape no longer reads a unary mark. -/
def guessMachine {n : ℕ} (counter witness : Fin n) : NTM n where
  Q := Bool
  qstart := false
  qhalt := true
  δ := fun choice _ input work output =>
    if work counter = Γ.one then
      (false, (fun i => if i = counter then Γw.blank else
        if i = witness then Γw.ofBool choice else readBackWrite (work i)),
        readBackWrite output, idleDir input,
        (fun i => if i = counter ∨ i = witness then .right else idleDir (work i)),
        idleDir output)
    else
      (true, (fun i => readBackWrite (work i)), readBackWrite output,
        idleDir input, (fun i => idleDir (work i)), idleDir output)
  δ_right_of_start := by
    intro choice state input work output
    dsimp only
    split
    · refine ⟨idleDir_right_of_start, ?_, idleDir_right_of_start⟩
      intro i hi
      change (if i = counter ∨ i = witness then .right else idleDir (work i)) = .right
      by_cases h : i = counter ∨ i = witness
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]
        exact idleDir_right_of_start hi
    · exact ⟨idleDir_right_of_start, fun _ => idleDir_right_of_start,
        idleDir_right_of_start⟩

/-- One active guessing step consumes a mark and appends its choice to the witness. -/
theorem guessMachine_step {n : ℕ} (counter witness : Fin n) (hne : counter ≠ witness)
    (choice : Bool) (c : Cfg n (guessMachine counter witness).Q)
    (hstate : c.state = false) (hcounter : (c.work counter).read = Γ.one)
    (hinput : c.input.read ≠ Γ.start) (houtput : c.output.read ≠ Γ.start)
    (hother : ∀ i, i ≠ counter → i ≠ witness → (c.work i).read ≠ Γ.start) :
    (guessMachine counter witness).trace 1 (fun _ => choice) c =
      { state := false, input := c.input,
        work := fun i => if i = counter then (c.work counter).writeAndMove Γ.blank .right
          else if i = witness then
            (c.work witness).writeAndMove (Γ.ofBool choice) .right else c.work i,
        output := c.output } := by
  simp only [NTM.trace, guessMachine, hstate, Bool.false_eq_true, ↓reduceIte, hcounter]
  apply Cfg.ext
  · rfl
  · simp only [idleDir, hinput, ↓reduceIte, Tape.move]
  · funext i
    by_cases hc : i = counter
    · subst i
      simp
    · by_cases hw : i = witness
      · subst i
        simp only [hne.symm, ↓reduceIte, or_true, Γw.ofBool_toΓ]
      · simp only [hc, hw, ↓reduceIte, or_self]
        exact Tape.writeAndMove_readBack_idle_of_ne_start _ (hother i hc hw)
  · exact Tape.writeAndMove_readBack_idle_of_ne_start _ houtput

/-- Inspecting a blank counter halts without changing any already-started tape. -/
theorem guessMachine_stop {n : ℕ} (counter witness : Fin n) (choice : Bool)
    (c : Cfg n (guessMachine counter witness).Q) (hstate : c.state = false)
    (hcounter : (c.work counter).read = Γ.blank) (hinput : c.input.read ≠ Γ.start)
    (houtput : c.output.read ≠ Γ.start) (hwork : ∀ i, (c.work i).read ≠ Γ.start) :
    (guessMachine counter witness).trace 1 (fun _ => choice) c = { c with state := true } := by
  simp only [NTM.trace, guessMachine, hstate, Bool.false_eq_true, ↓reduceIte, hcounter,
    show Γ.blank ≠ Γ.one by decide, ↓reduceIte]
  apply Cfg.ext
  · rfl
  · simp only [idleDir, hinput, ↓reduceIte, Tape.move]
  · funext i
    exact Tape.writeAndMove_readBack_idle_of_ne_start _ (hwork i)
  · exact Tape.writeAndMove_readBack_idle_of_ne_start _ houtput

end RelativizedClasses
