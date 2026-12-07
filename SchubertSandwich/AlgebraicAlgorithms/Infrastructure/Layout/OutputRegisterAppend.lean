import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.RewindRegisters
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RunRegisterBounds
import Complexitylib.Models.TuringMachine.Tape.Encoding

/-! # Writing packed code prefixes and suffixes to the final tape -/

namespace RelativizedClasses

open Complexity Complexity.TM

private def outputAdvance (frame : MachineTapes n) (bit : Bool) : MachineTapes n :=
  { frame with output := frame.output.writeAndMove (Γ.ofBool bit) .right }

private theorem outputAdvance_parked {frame : MachineTapes n} (parked : frame.Parked)
    (bit : Bool) : (outputAdvance frame bit).Parked := by
  refine ⟨parked.1, parked.2.1, ?_⟩
  have old := parked.2.2
  refine ⟨?_, fun j positive => ?_⟩
  · simp only [outputAdvance, Tape.writeAndMove, Tape.move, Tape.write_head]
    omega
  · simp only [outputAdvance, Tape.writeAndMove, Tape.move_cells, Tape.write,
      Nat.ne_of_gt old.1, ↓reduceIte]
    by_cases current : j = frame.output.head
    · rw [current, Function.update_self]
      exact Γ.ofBool_ne_start bit
    · rw [Function.update_of_ne current]
      exact old.2 j positive

/-- One instruction of a fixed gate prefix can be written in a single transition. -/
def emitOutputBitTM {n : ℕ} (bit : Bool) : TM n where
  Q := Bool
  qstart := false
  qhalt := true
  δ _ input work _ :=
    (true, readBackWrite ∘ work, Γw.ofBool bit, idleDir input,
      fun i => idleDir (work i), .right)
  δ_right_of_start := by
    intro q input work output
    exact ⟨idleDir_right_of_start, fun _ => idleDir_right_of_start, fun _ => rfl⟩

private theorem emitOutputBit_step {frame : MachineTapes n} (parked : frame.Parked)
    (bit : Bool) :
    (emitOutputBitTM bit).step (frame.atState false) =
      some ((outputAdvance frame bit).atState true) := by
  unfold TM.step
  simp only [emitOutputBitTM, MachineTapes.atState, Bool.false_eq_true, ite_false,
    Option.some.injEq, Function.comp_apply, Γw.ofBool_toΓ]
  exact Cfg.ext rfl parked.1.move_idle
    (funext fun i => (parked.2.1 i).writeAndMove_readBack_idle) rfl

/-- Concatenate a fixed prefix to the output tape. -/
def emitOutputPrefixTM {n : ℕ} : List Bool → TM n
  | [] => skipTM
  | bit :: rest => seqTM (emitOutputBitTM bit) (emitOutputPrefixTM rest)

/-- A fixed opcode is written at the original output head, preserving all source registers. -/
theorem emitOutputPrefix_between {n inputLength space : ℕ} (bits : List Bool)
    (frame : MachineTapes n) (parked : frame.Parked) (markers : frame.Markers)
    (fits : (frame.atState ()).WithinDecisionSpace inputLength space)
    (positive : 1 ≤ space) (written : List Bool)
    (prefixFits : frame.output.HasBinaryPrefix written) :
    ∃ last, WorkspaceBetween (emitOutputPrefixTM bits) frame last inputLength (space +
      bits.length) ∧
      last.Parked ∧ last.input = frame.input ∧ last.work = frame.work ∧
      last.output.HasBinaryPrefix (written ++ bits) := by
  induction bits generalizing frame space written with
  | nil =>
    have same := parkedSkip_between frame parked
      (show (frame.atState (skipTM (n := n)).qstart).WithinDecisionSpace inputLength space
        from fits)
    exact ⟨frame, by simpa only [List.length_nil, Nat.add_zero, emitOutputPrefixTM] using same,
      parked, rfl, rfl, by simpa only [List.append_nil] using prefixFits⟩
  | cons bit rest ih =>
    let middle := outputAdvance frame bit
    have one : WorkspaceBetween (emitOutputBitTM bit) frame middle inputLength (space + 1) :=
      WorkspaceBetween.of_timed (show (frame.atState false).WithinDecisionSpace inputLength space
        from fits) (.step (emitOutputBit_step parked bit) .zero)
    have mark := one.markers markers
    have off := outputAdvance_parked parked bit
    have hFit : (middle.atState ()).WithinDecisionSpace inputLength (space + 1) := by
      obtain ⟨time, visited⟩ := one.2
      exact one.1 _ (TM.reaches_of_reachesIn visited)
    obtain ⟨last, tail, finParked, input, work, prefixResult⟩ :=
      ih middle off mark hFit (by omega) (written ++ [bit])
        (Tape.hasBinaryPrefix_write_bit bit prefixFits)
    have bound : space + 1 + rest.length = space + (bit :: rest).length := by
      simp only [List.length_cons]
      omega
    rw [bound] at tail
    refine ⟨last, (one.mono (by simp :
      space + 1 ≤ space + (bit :: rest).length)).seq_parked
      (by omega) (markers.cfg _) off tail, finParked, input, work, ?_⟩
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using prefixResult

/-- Copy a register into the current output prefix without touching its stored bits. -/
def emitFromRegisterTM {n : ℕ} (source : Fin n) : TM n where
  Q := CopyPhase
  qstart := .copying
  qhalt := .done
  δ _ input work output :=
    let selected := match work source with
      | .zero => some false
      | .one => some true
      | _ => none
    (if selected.isSome then CopyPhase.copying else CopyPhase.done, readBackWrite ∘ work,
      (selected.map Γw.ofBool).getD (readBackWrite output), idleDir input,
      fun i => if i = source ∧ selected.isSome then .right else idleDir (work i),
      if selected.isSome then .right else idleDir output)
  δ_right_of_start := by
    intro q input work output
    refine ⟨idleDir_right_of_start, fun i h => ?_, fun h => ?_⟩
    · simp [idleDir, h]
    · simp [idleDir, h]

private def emitRegisterFrame (frame : MachineTapes n) (source : Fin n) (bit : Bool) :
    MachineTapes n :=
  (outputAdvance frame bit).setWork source ((frame.work source).move .right)

private theorem emitRegisterFrame_parked {frame : MachineTapes n}
    (parked : frame.Parked) (source : Fin n) (bit : Bool) :
    (emitRegisterFrame frame source bit).Parked :=
  (outputAdvance frame bit).setWork_parked (outputAdvance_parked parked bit)
    ⟨by change 1 ≤ (frame.work source).head + 1; omega, (parked.2.1 source).2⟩

private theorem emitFromRegister_step {frame : MachineTapes n}
    (parked : frame.Parked) (source : Fin n) (bit : Bool)
    (input : (frame.work source).read = Γ.ofBool bit) :
    (emitFromRegisterTM source).step (frame.atState .copying) =
      some ((emitRegisterFrame frame source bit).atState .copying) := by
  have active : (match (frame.work source).read with
      | .zero => some false | .one => some true | _ => none) = some bit := by
    rw [input]
    cases bit <;> rfl
  unfold TM.step
  simp only [emitFromRegisterTM, MachineTapes.atState, reduceCtorEq, ite_false, active,
    Option.isSome_some, ite_true, Option.map_some, Option.getD_some, and_true, Option.some.injEq,
    Function.comp_apply, Γw.ofBool_toΓ]
  refine Cfg.ext rfl parked.1.move_idle ?_ rfl
  funext i
  by_cases same : i = source
  · subst i
    simp only [emitRegisterFrame, MachineTapes.setWork_at, ↓reduceIte]
    rw [Tape.writeAndMove, write_readBack _ (parked.2.1 source).read_ne_start]
  · change (frame.work i).writeAndMove (readBackWrite (frame.work i).read).toΓ
      (if i = source then .right else idleDir (frame.work i).read) =
        (emitRegisterFrame frame source bit).work i
    rw [ite_eq_right same, show (emitRegisterFrame frame source bit).work i = frame.work i from
      MachineTapes.setWork_elsewhere _ same _]
    exact (parked.2.1 i).writeAndMove_readBack_idle

private theorem emitFromRegister_stop {frame : MachineTapes n}
    (parked : frame.Parked) (source : Fin n) (input : (frame.work source).read = Γ.blank) :
    (emitFromRegisterTM source).step (frame.atState .copying) = some (frame.atState .done) := by
  unfold TM.step
  simp only [emitFromRegisterTM, MachineTapes.atState, reduceCtorEq, ite_false, input,
    Option.isSome_none, Option.map_none, Option.getD_none, and_false, Option.some.injEq,
    Function.comp_apply]
  exact Cfg.ext rfl parked.1.move_idle
    (funext fun i => (parked.2.1 i).writeAndMove_readBack_idle)
    parked.2.2.writeAndMove_readBack_idle

private theorem emitFromRegister_run {frame : MachineTapes n}
    (parked : frame.Parked) (source : Fin n) {word written : List Bool}
    (reading : (frame.work source).HasBinarySuffix word) (prefixFits : frame.output.HasBinaryPrefix
      written) :
    ∃ (last : MachineTapes n),
      (emitFromRegisterTM source).reachesIn (word.length + 1) (frame.atState .copying)
        (last.atState .done) ∧ last.Parked ∧ last.input = frame.input ∧
      last.output.HasBinaryPrefix (written ++ word) := by
  induction word generalizing frame written with
  | nil =>
    exact ⟨frame, .step (emitFromRegister_stop parked source reading.read_nil) .zero,
      parked, rfl, by simpa only [List.append_nil] using prefixFits⟩
  | cons bit word ih =>
    let mid := emitRegisterFrame frame source bit
    have moved : mid.work source = (frame.work source).move .right :=
      MachineTapes.setWork_at _ _ _
    obtain ⟨last, more, endParked, input, result⟩ := ih (emitRegisterFrame_parked parked source bit)
      (moved.symm ▸ reading.move_right_cons) (Tape.hasBinaryPrefix_write_bit bit prefixFits)
    exact ⟨last, .step (emitFromRegister_step parked source bit reading.read_cons) more,
      endParked, input, by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using result⟩

/-- Finishing a binary or unary descriptor copies the final parked word in linear space. -/
theorem emitFromRegister_between {n inputLength space : ℕ} (frame : MachineTapes n)
    (parked : frame.Parked) (source : Fin n) {word written : List Bool}
    (reading : (frame.work source).HasBinarySuffix word) (prefixFits : frame.output.HasBinaryPrefix
      written)
    (fits : (frame.atState ()).WithinDecisionSpace inputLength space) :
    ∃ last, WorkspaceBetween (emitFromRegisterTM source) frame last inputLength
      (space + word.length + 1) ∧ last.Parked ∧ last.input = frame.input ∧
      last.output.HasBinaryPrefix (written ++ word) := by
  obtain ⟨last, run, more⟩ := emitFromRegister_run parked source reading prefixFits
  exact ⟨last, (WorkspaceBetween.of_timed
    (show (frame.atState (emitFromRegisterTM source).qstart).WithinDecisionSpace inputLength space
      from fits) run).mono (by omega), more⟩

end RelativizedClasses
