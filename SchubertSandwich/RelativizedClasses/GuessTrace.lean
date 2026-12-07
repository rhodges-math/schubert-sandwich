import SchubertSandwich.RelativizedClasses.GuessMachine
import Complexitylib.Models.TuringMachine.Trace
import Mathlib.Data.List.OfFn

/-!
# Choice streams written as witnesses

During the bounded guessing phase, the first consumed choices are exactly the witness bits already
written. The unary counter proves that every path stops after the prescribed number of choices.
-/

namespace RelativizedClasses

open Complexity
open Complexity.TM

/-- The finite initial segment of an infinite Boolean choice stream. -/
def choicePrefix (choices : ℕ → Bool) (length : ℕ) : List Bool :=
  List.ofFn fun i : Fin length => choices i.val

/-- Extending a choice prefix adds precisely the next choice. -/
theorem choicePrefix_succ (choices : ℕ → Bool) (length : ℕ) :
    choicePrefix choices (length + 1) = choicePrefix choices length ++ [choices length] := by
  simpa only [choicePrefix, List.concat_eq_append, Fin.val_castSucc, Fin.val_last] using
    (List.ofFn_succ' (fun i : Fin (length + 1) => choices i.val))

/-- Extending a finite word by false choices reproduces the word as its exact choice prefix. -/
theorem choicePrefix_getD (bits : List Bool) :
    choicePrefix (fun i => (bits[i]?).getD false) bits.length = bits := by
  unfold choicePrefix
  have heq : (fun i : Fin bits.length => (bits[i.val]?).getD false) =
      (fun i : Fin bits.length => bits[i.val]) := by
    funext i
    simp only [List.getElem?_eq_getElem i.isLt, Option.getD_some]
  rw [heq]
  exact List.ofFn_getElem

/-- Tape and state invariants after a given number of active guessing transitions. -/
structure GuessProgress {n : ℕ} (counter witness : Fin n) (total used : ℕ)
    (choices : ℕ → Bool) (input : Tape) (work : Fin n → Tape) (output : Tape)
    (current : Cfg n (guessMachine counter witness).Q) : Prop where
  /-- The machine remains in the generating state before inspecting the final blank. -/
  state : current.state = false
  /-- The input is unchanged. -/
  input_eq : current.input = input
  /-- The output tape is unchanged. -/
  output_eq : current.output = output
  /-- Exactly the consumed number of unary marks have been erased. -/
  counter_shape : (current.work counter).HasCounterRemainder used total
  /-- The witness contains exactly the consumed choices. -/
  witness_eq : current.work witness = witnessTape (choicePrefix choices used)
  /-- Every other scratch tape is unchanged. -/
  other_eq : ∀ i, i ≠ counter → i ≠ witness → current.work i = work i

/-- One active transition advances the exact choice-prefix invariant. -/
theorem GuessProgress.step {n : ℕ} {counter witness : Fin n} (hne : counter ≠ witness)
    {total used : ℕ} {choices : ℕ → Bool} {input output : Tape} {work : Fin n → Tape}
    {current : Cfg n (guessMachine counter witness).Q}
    (h : GuessProgress counter witness total used choices input work output current)
    (hremaining : used < total) (hin : input.read ≠ Γ.start)
    (hout : output.read ≠ Γ.start)
    (hwork : ∀ i, i ≠ counter → i ≠ witness → (work i).read ≠ Γ.start) :
    GuessProgress counter witness total (used + 1) choices input work output
      ((guessMachine counter witness).trace 1 (fun _ => choices used) current) := by
  rw [guessMachine_step counter witness hne _ current h.state
    (Tape.hasCounterRemainder_read_one_of_remaining h.counter_shape hremaining)
    (h.input_eq ▸ hin) (h.output_eq ▸ hout)
    (fun i hc hw => h.other_eq i hc hw ▸ hwork i hc hw)]
  refine ⟨rfl, h.input_eq, h.output_eq, ?_, ?_, ?_⟩
  · simpa only [ite_eq_left_iff, ↓reduceIte] using
      Tape.hasCounterRemainder_consume h.counter_shape hremaining
  · simp only [hne.symm, ↓reduceIte, h.witness_eq, witnessTape_append, choicePrefix_succ]
  · intro i hc hw
    simpa only [hc, hw, ↓reduceIte] using h.other_eq i hc hw

/-- Every finite prefix of the bounded run writes exactly that prefix of the choice stream. -/
theorem guessMachine_prefix {n : ℕ} (counter witness : Fin n) (hne : counter ≠ witness)
    (total : ℕ) (choices : ℕ → Bool) (input output : Tape) (work : Fin n → Tape)
    (hcounter : (work counter).HasUnaryCounter total)
    (hwitness : work witness = witnessTape []) (hin : input.read ≠ Γ.start)
    (hout : output.read ≠ Γ.start)
    (hwork : ∀ i, i ≠ counter → i ≠ witness → (work i).read ≠ Γ.start)
    (used : ℕ) (hused : used ≤ total) :
    GuessProgress counter witness total used choices input work output
      ((guessMachine counter witness).trace used (fun i => choices i.val)
        { state := false, input := input, work := work, output := output }) := by
  induction used with
  | zero =>
      exact ⟨rfl, rfl, rfl, Tape.hasUnaryCounter_iff_remainder_zero.mp hcounter,
        hwitness, fun _ _ _ => rfl⟩
  | succ used ih =>
      rw [NTM.trace_snoc]
      exact (ih (by omega)).step hne (by omega) hin hout hwork

/-- The final blank inspection halts with exactly the prescribed choice prefix on the witness. -/
theorem guessMachine_run {n : ℕ} (counter witness : Fin n) (hne : counter ≠ witness)
    (total : ℕ) (choices : ℕ → Bool) (input output : Tape) (work : Fin n → Tape)
    (hcounter : (work counter).HasUnaryCounter total)
    (hwitness : work witness = witnessTape []) (hin : input.read ≠ Γ.start)
    (hout : output.read ≠ Γ.start)
    (hwork : ∀ i, i ≠ counter → i ≠ witness → (work i).read ≠ Γ.start) :
    let initial : Cfg n (guessMachine counter witness).Q :=
      { state := false, input := input, work := work, output := output }
    (guessMachine counter witness).trace (total + 1) (fun i => choices i.val) initial =
      { (guessMachine counter witness).trace total (fun i => choices i.val) initial with
        state := true } := by
  dsimp only
  have h := guessMachine_prefix counter witness hne total choices input output work
    hcounter hwitness hin hout hwork total le_rfl
  rw [NTM.trace_snoc]
  apply guessMachine_stop counter witness _ _ h.state
  · exact Tape.hasCounterRemainder_read_blank_of_done h.counter_shape
  · exact fun heq => hin ((congrArg Tape.read h.input_eq).symm.trans heq)
  · exact fun heq => hout ((congrArg Tape.read h.output_eq).symm.trans heq)
  · intro i
    by_cases hc : i = counter
    · subst i
      rw [Tape.hasCounterRemainder_read_blank_of_done h.counter_shape]
      decide
    · by_cases hw : i = witness
      · subst i
        rw [h.witness_eq, witnessTape_read]
        decide
      · rw [h.other_eq i hc hw]
        exact hwork i hc hw

end RelativizedClasses
