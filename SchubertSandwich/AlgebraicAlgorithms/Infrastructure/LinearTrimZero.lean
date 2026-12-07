import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.LinearDescriptorBasics
import Complexitylib.Models.TuringMachine.Tape.Encoding

/-! # Linear-time removal of leading zero digits -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Write every binary digit starting from the first one. -/
def trimLeadingZeroTM : TM 0 where
  Q := Option Bool
  qstart := some false
  qhalt := none
  δ state input _ output :=
    let copying := state.getD false
    let action :=
      match input with
      | .start => (state, none, Dir3.right)
      | .blank => (none, none, Dir3.stay)
      | .one => (some true, some true, Dir3.right)
      | .zero => (state, if copying then some false else none, Dir3.right)
    (action.1, fun idx => Fin.elim0 idx,
      (action.2.1.map Γw.ofBool).getD (readBackWrite output), action.2.2,
      fun idx => Fin.elim0 idx, if action.2.1.isSome then Dir3.right else idleDir output)
  δ_right_of_start := by
    intro state input work output
    refine ⟨fun h => by simp [h], fun i => Fin.elim0 i, fun h => ?_⟩
    cases input <;> simp [idleDir, h]

/-- Read all bits if a one was already emitted, and otherwise skip leading zeros. -/
def trimLeadingDigits (copying : Bool) (digits : List Bool) : List Bool :=
  if copying then digits else digits.dropWhile Bool.not

private theorem trimLeadingDigits_cons (copying bit : Bool) (tail : List Bool) :
    trimLeadingDigits copying (bit :: tail) =
      if copying || bit then bit :: trimLeadingDigits true tail else trimLeadingDigits
        false tail := by
  cases copying <;> cases bit <;> simp [trimLeadingDigits, List.dropWhile]

private def trimLeadingCfg (mode : Option Bool) (input output : Tape) : Cfg 0 trimLeadingZeroTM.Q :=
  ⟨mode, input, fun i => Fin.elim0 i, output⟩

private theorem trimLeading_step (copying bit : Bool) {rest before : List Bool}
    {input output : Tape} (source : input.HasBinarySuffix (bit :: rest))
    (written : output.HasBinaryPrefix before) :
    let emit := copying || bit
    trimLeadingZeroTM.step (trimLeadingCfg (some copying) input output) =
      some (trimLeadingCfg (some emit) (input.move .right)
        (if emit then output.writeAndMove (Γ.ofBool bit) .right else output)) := by
  have readInput : input.read = Γ.ofBool bit := source.read_cons
  have readOutput : output.read = Γ.blank := written.read_blank
  have idle : output.writeAndMove Γ.blank .stay = output := by
    simpa [readOutput, readBackWrite, idleDir] using
      Tape.writeAndMove_readBack_idle_of_ne_start output (by rw [readOutput]; decide)
  cases copying <;> cases bit <;>
    simp [trimLeadingCfg, trimLeadingZeroTM, TM.step, Γ.ofBool, Γw.ofBool,
      readInput, readOutput, idleDir]
  all_goals first | exact zeroWorkFrame_eq _ _ | exact ⟨zeroWorkFrame_eq _ _, idle⟩

private theorem trimLeading_stop (copying : Bool) {before : List Bool}
    {input output : Tape} (source : input.HasBinarySuffix [])
    (written : output.HasBinaryPrefix before) :
    trimLeadingZeroTM.step (trimLeadingCfg (some copying) input output) =
      some (trimLeadingCfg none input output) := by
  have readInput : input.read = Γ.blank := source.read_nil
  have readOutput : output.read = Γ.blank := written.read_blank
  have idle : output.write Γ.blank = output := by
    simpa [readOutput, readBackWrite] using write_readBack output (by rw [readOutput]; decide)
  simp [trimLeadingCfg, trimLeadingZeroTM, TM.step, readInput, readOutput, idleDir, Tape.move,
    Tape.writeAndMove]
  exact ⟨zeroWorkFrame_eq _ _, idle⟩

private theorem trimLeading_run (copying : Bool) {rest before : List Bool}
    {input output : Tape} (source : input.HasBinarySuffix rest)
    (written : output.HasBinaryPrefix before) :
    ∃ final, trimLeadingZeroTM.reachesIn (rest.length + 1)
      (trimLeadingCfg (some copying) input output) final ∧ final.state = none ∧
        final.output.HasBinaryPrefix (before ++ trimLeadingDigits copying rest) := by
  induction rest generalizing before copying input output with
  | nil =>
    refine ⟨trimLeadingCfg none input output,
      .step (trimLeading_stop copying source written) .zero, rfl, ?_⟩
    simpa [trimLeadingDigits, trimLeadingCfg] using written
  | cons bit rest ih =>
    let emit := copying || bit
    have head := trimLeading_step copying bit source written
    have avail := source.move_right_cons
    dsimp only at head
    by_cases hw : emit = true
    · have ready := Tape.hasBinaryPrefix_write_bit bit written
      have moved := ih emit avail ready
      obtain ⟨last, more, stopped, result⟩ := moved
      rw [ite_eq_left hw] at head
      refine ⟨last, .step head more, stopped, ?_⟩
      rw [trimLeadingDigits_cons, ite_eq_left hw]
      simpa only [hw, List.append_assoc, List.cons_append, List.nil_append] using result
    · have moved := ih emit avail written
      obtain ⟨last, more, stopped, result⟩ := moved
      rw [ite_eq_right hw] at head
      refine ⟨last, .step head more, stopped, ?_⟩
      rw [trimLeadingDigits_cons, ite_eq_right hw]
      simpa only [Bool.eq_false_of_not_eq_true hw] using result

end RelativizedClasses
