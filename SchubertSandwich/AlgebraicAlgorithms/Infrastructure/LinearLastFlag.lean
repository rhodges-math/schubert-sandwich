import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.LinearDescriptorBasics
import Complexitylib.Models.TuringMachine.Tape.Encoding

/-! # Finite-state readout of the final comparison flag -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Scan a Boolean word and emit its last bit, using false for the empty word. -/
def lastFlagTM : TM 0 where
  Q := Option Bool
  qstart := some false
  qhalt := none
  δ mode input _ output :=
    let state := match input with
      | .start => mode
      | .zero => some false
      | .one => some true
      | .blank => none
    let write := if input = .blank then Γw.ofBool (mode.getD false) else readBackWrite output
    (state, fun i => Fin.elim0 i, write, if input = .blank then .stay else .right,
      fun i => Fin.elim0 i, if input = .blank then .right else idleDir output)
  δ_right_of_start := by
    intro mode input work output
    refine ⟨fun h => by simp [h], fun i => Fin.elim0 i, fun h => ?_⟩
    by_cases last : input = .blank <;> simp [last, h, idleDir]

private def lastFlagCfg (mode : Option Bool) (input output : Tape) :
    Cfg 0 lastFlagTM.Q := ⟨mode, input, Fin.elim0, output⟩

private theorem lastFlag_step (saved bit : Bool) {rest : List Bool} {input output : Tape}
    (source : input.HasBinarySuffix (bit :: rest)) (written : output.HasBinaryPrefix []) :
    lastFlagTM.step (lastFlagCfg (some saved) input output) =
      some (lastFlagCfg (some bit) (input.move .right) output) := by
  have inRead : input.read = Γ.ofBool bit := source.read_cons
  have outRead : output.read = Γ.blank := written.read_blank
  have idle : output.writeAndMove Γ.blank .stay = output := by
    simpa [outRead, readBackWrite, idleDir] using Tape.writeAndMove_readBack_idle_of_ne_start
      output (by rw [outRead]; decide)
  cases bit <;>
    simp [lastFlagTM, lastFlagCfg, TM.step, inRead, outRead, Γ.ofBool, readBackWrite, idleDir]
  all_goals exact ⟨zeroWorkFrame_eq _ _, idle⟩

private theorem lastFlag_stop (saved : Bool) {input output : Tape}
    (empty : input.HasBinarySuffix []) :
    lastFlagTM.step (lastFlagCfg (some saved) input output) =
      some (lastFlagCfg none input (output.writeAndMove (Γ.ofBool saved) .right)) := by
  have read : input.read = Γ.blank := empty.read_nil
  cases saved <;> simp [lastFlagTM, lastFlagCfg, TM.step, read, Tape.move,
    Γw.ofBool, Γ.ofBool]
  all_goals exact zeroWorkFrame_eq _ _

private theorem lastFlag_run (saved : Bool) {rest : List Bool} {input output : Tape}
    (source : input.HasBinarySuffix rest) (written : output.HasBinaryPrefix []) :
    ∃ finish, lastFlagTM.reachesIn (rest.length + 1)
        (lastFlagCfg (some saved) input output) finish ∧
      lastFlagTM.halted finish ∧ finish.output.HasOutput [rest.getLastD saved] := by
  induction rest generalizing saved input with
  | nil =>
    exact ⟨lastFlagCfg none input (output.writeAndMove (Γ.ofBool saved) .right),
      .step (lastFlag_stop saved source) .zero, rfl,
      (Tape.hasBinaryPrefix_write_bit saved written).hasOutput⟩
  | cons bit rest ih =>
    obtain ⟨finish, tail, halt, result⟩ := ih bit source.move_right_cons
    have eq : (bit :: rest).getLastD saved = rest.getLastD bit := by cases rest <;> rfl
    exact ⟨finish, .step (lastFlag_step saved bit source written) tail, halt, eq.symm ▸ result⟩

/-- The flag extractor has a linear-time machine on arbitrary packed input words. -/
theorem lastFlag_linearTime : LinearTimeWord (fun word => [word.getLastD false]) := by
  refine ⟨0, lastFlagTM, 2, by decide, fun word => ?_⟩
  let started := lastFlagCfg (some false) (registerWord word) parkedBlank
  have init : lastFlagTM.step (lastFlagTM.initCfg word) = some started := by
    simp [lastFlagTM, lastFlagCfg, TM.step, started, registerWord, parkedBlank, Tape.read,
      Tape.init, Tape.move, idleDir, Tape.writeAndMove, Tape.write, readBackWrite]
    exact zeroWorkFrame_eq _ _
  obtain ⟨finish, trace, halt, output⟩ := lastFlag_run false
    (Tape.init_move_right_hasBinarySuffix word) Tape.init_nil_move_right_hasBinaryPrefix_nil
  exact ⟨finish, word.length + 2, by change word.length + 2 ≤ 2 * (word.length + 1); omega,
    .step init trace, halt, output⟩

end RelativizedClasses
