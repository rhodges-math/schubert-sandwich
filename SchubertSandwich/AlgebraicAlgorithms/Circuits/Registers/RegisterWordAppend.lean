import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RegisterDiscipline
import Complexitylib.Models.TuringMachine.Tape.Encoding

/-! # Appending one parked tape word to another -/

namespace RelativizedClasses

open Complexity Complexity.TM

private def appendRegisterFrame {n : ℕ} (frame : MachineTapes n) (src dst : Fin n)
    (bit : Bool) : MachineTapes n :=
  (frame.setWork src ((frame.work src).move .right)).setWork dst
    ((frame.work dst).writeAndMove (Γ.ofBool bit) .right)

private theorem appendRegisterFrame_parked {n : ℕ} {frame : MachineTapes n}
    (parked : frame.Parked) (src dst : Fin n) (bit : Bool) :
    (appendRegisterFrame frame src dst bit).Parked := by
  have p := parked.2.1 src
  have source : Parked ((frame.work src).move .right) := by
    exact ⟨by change 1 ≤ (frame.work src).head + 1; omega, p.2⟩
  have target : Parked ((frame.work dst).writeAndMove (Γ.ofBool bit) .right) := by
    have p := parked.2.1 dst
    refine ⟨?_, fun i positive => ?_⟩
    · simp only [Tape.writeAndMove, Tape.move, Tape.write_head]
      omega
    · simp only [Tape.writeAndMove, Tape.move_cells, Tape.write, Nat.ne_of_gt p.1, ↓reduceIte]
      by_cases atHead : i = (frame.work dst).head
      · rw [atHead, Function.update_self]
        exact Γ.ofBool_ne_start bit
      · rw [Function.update_of_ne atHead]
        exact p.2 i positive
  exact (frame.setWork src _).setWork_parked (frame.setWork_parked parked source) target

private theorem appendRegister_step {n : ℕ} {src dst : Fin n} (different : src ≠ dst)
    {frame : MachineTapes n} (parked : frame.Parked) (bit : Bool)
    (read : (frame.work src).read = Γ.ofBool bit) :
    (copyWorkToWorkTM src dst).step (frame.atState .copying) =
      some ((appendRegisterFrame frame src dst bit).atState .copying) := by
  have notBlank : (frame.work src).read ≠ Γ.blank := by
    rw [read]
    exact Γ.ofBool_ne_blank bit
  unfold TM.step
  simp only [MachineTapes.atState, copyWorkToWorkTM, reduceCtorEq,
    ite_false, notBlank, Option.some.injEq]
  refine Cfg.ext rfl parked.1.move_idle ?_ parked.2.2.writeAndMove_readBack_idle
  funext i
  by_cases atDst : i = dst
  · subst i
    simp only [appendRegisterFrame, MachineTapes.setWork_at, ↓reduceIte]
    rw [read]
    cases bit <;> rfl
  · by_cases atSrc : i = src
    · subst i
      simp only [different, ↓reduceIte, appendRegisterFrame]
      rw [MachineTapes.setWork_elsewhere _ different _, MachineTapes.setWork_at,
        Tape.writeAndMove, write_readBack _ (parked.2.1 src).read_ne_start]
    · simp only [atDst, atSrc, ↓reduceIte, appendRegisterFrame]
      rw [MachineTapes.setWork_elsewhere _ atDst _, MachineTapes.setWork_elsewhere _ atSrc _]
      exact (parked.2.1 i).writeAndMove_readBack_idle

private theorem appendRegister_stop {n : ℕ} {src dst : Fin n} {frame : MachineTapes n}
    (parked : frame.Parked) (finished : (frame.work src).read = Γ.blank) :
    (copyWorkToWorkTM src dst).step (frame.atState .copying) = some (frame.atState .done) := by
  unfold TM.step
  simp only [MachineTapes.atState, copyWorkToWorkTM, reduceCtorEq,
    ite_false, finished, ite_true, Option.some.injEq]
  exact Cfg.ext rfl parked.1.move_idle
    (funext fun i => (parked.2.1 i).writeAndMove_readBack_idle)
    parked.2.2.writeAndMove_readBack_idle

private theorem appendRegister_run {n : ℕ} {src dst : Fin n} (different : src ≠ dst)
    {frame : MachineTapes n} (parked : frame.Parked) {before word : List Bool}
    (withWord : (frame.work src).HasBinarySuffix word)
    (withPrefix : (frame.work dst).HasBinaryPrefix before) :
    ∃ finish : MachineTapes n,
      (copyWorkToWorkTM src dst).reachesIn (word.length + 1) (frame.atState .copying)
          (finish.atState .done) ∧
      finish.Parked ∧ finish.input = frame.input ∧ finish.output = frame.output ∧
      (∀ i, i ≠ src → i ≠ dst → finish.work i = frame.work i) ∧
      (finish.work src).cells = (frame.work src).cells ∧
      (finish.work dst).HasBinaryPrefix (before ++ word) := by
  induction word generalizing before frame with
  | nil =>
    exact ⟨frame, .step (appendRegister_stop parked withWord.read_nil) .zero, parked, rfl, rfl,
      fun _ _ _ => rfl, rfl, by simpa only [List.append_nil] using withPrefix⟩
  | cons bit word ih =>
    let next := appendRegisterFrame frame src dst bit
    have source : next.work src = (frame.work src).move .right := by
      simp only [next, appendRegisterFrame, MachineTapes.setWork_elsewhere _ different _,
        MachineTapes.setWork_at]
    have target : next.work dst = (frame.work dst).writeAndMove (Γ.ofBool bit) .right :=
      MachineTapes.setWork_at ..
    obtain ⟨finish, run, park, input, output, outside, cells, result⟩ :=
      ih (appendRegisterFrame_parked parked src dst bit)
        (source.symm ▸ withWord.move_right_cons)
        (target.symm ▸ Tape.hasBinaryPrefix_write_bit bit withPrefix)
    refine ⟨finish, .step (appendRegister_step different parked bit withWord.read_cons) run,
      park, input, output, ?_, ?_, ?_⟩
    · intro i notSrc notDst
      rw [outside i notSrc notDst]
      simp only [appendRegisterFrame, MachineTapes.setWork_elsewhere _ notSrc _,
        MachineTapes.setWork_elsewhere _ notDst _]
    · refine cells.trans ?_
      rw [source, Tape.move_cells]
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using result

/-- Copy one source after an existing prefix, using workspace linear in the copied suffix. -/
theorem appendRegister_between {n : ℕ} {src dst : Fin n} (different : src ≠ dst)
    {frame : MachineTapes n} (parked : frame.Parked) {before word : List Bool}
    (withWord : (frame.work src).HasBinarySuffix word)
    (withPrefix : (frame.work dst).HasBinaryPrefix before) {inputLength space : ℕ}
    (fit : (frame.atState (copyWorkToWorkTM src dst).qstart).WithinDecisionSpace inputLength
      space) :
    ∃ finish : MachineTapes n,
      WorkspaceBetween (copyWorkToWorkTM src dst) frame finish inputLength (space +
        word.length + 1) ∧
      finish.Parked ∧ finish.input = frame.input ∧ finish.output = frame.output ∧
      (∀ i, i ≠ src → i ≠ dst → finish.work i = frame.work i) ∧
      (finish.work src).cells = (frame.work src).cells ∧
      (finish.work dst).HasBinaryPrefix (before ++ word) := by
  obtain ⟨finish, trace, ends⟩ := appendRegister_run different parked withWord withPrefix
  exact ⟨finish, (WorkspaceBetween.of_timed fit trace).mono (by omega), ends⟩

end RelativizedClasses
