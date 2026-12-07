import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.ParkedRegisterAppend
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Binary.CursorFrames

/-! # Seeking the first blank of a packed work register -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Move just the selected head to the end of its binary word. -/
def seekBinaryEndTM {n : ℕ} (slot : Fin n) : TM n where
  Q := Bool
  qstart := false
  qhalt := true
  δ _ input work output :=
    (decide (work slot = Γ.blank), fun i => readBackWrite (work i),
      readBackWrite output, idleDir input,
      fun i => if i = slot ∧ work i ≠ Γ.blank then .right else idleDir (work i), idleDir output)
  δ_right_of_start := by
    intro _ input work output
    refine ⟨by simp [idleDir], fun i => ?_, by simp [idleDir]⟩
    intro start
    by_cases same : i = slot
    · subst i
      simp [start]
    · simp [same, start, idleDir]

private theorem seekBinaryEnd_step {n : ℕ} (slot : Fin n) (frame : MachineTapes n)
    (parked : frame.Parked) (word : List Bool) (position : ℕ) (below : position ≤ word.length) :
    let first := frame.setWork slot (binaryWordCursor word position)
    let last := frame.setWork slot (binaryWordCursor word (min (position + 1) word.length))
    (seekBinaryEndTM slot).step (first.atState false) =
      some (last.atState (decide (position = word.length))) := by
  let first := frame.setWork slot (binaryWordCursor word position)
  have selected : first.work slot = binaryWordCursor word position := MachineTapes.setWork_at _ _ _
  have firstParked : first.Parked := frame.setWork_parked parked (binaryWordCursor_parked
    word position)
  have reads : ((first.work slot).read = Γ.blank) ↔ position = word.length := by
    rw [selected]
    by_cases inside : position < word.length
    · rw [binaryWordCursor_read inside]
      cases word[position] <;> simp [Γ.ofBool, Nat.ne_of_lt inside]
    · have same : position = word.length := by omega
      rw [binaryWordCursor_blank (by omega), same]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
  dsimp only
  unfold TM.step
  change (if false = true then none else _) = _
  rw [ite_eq_right Bool.false_ne_true]
  apply congrArg some
  refine Cfg.ext ?_ ?_ ?_ ?_
  · change decide ((first.work slot).read = Γ.blank) = decide (position = word.length)
    by_cases atEnd : position = word.length
    · rw [decide_eq_true (reads.mpr atEnd), decide_eq_true atEnd]
    · rw [decide_eq_false (fun h => atEnd (reads.mp h)), decide_eq_false atEnd]
  · change frame.input.move (idleDir frame.input.read) = frame.input
    simp [idleDir, parked.1.read_ne_start, Tape.move]
  · funext i
    by_cases target : i = slot
    · subst i
      change (first.work slot).writeAndMove (readBackWrite (first.work slot).read).toΓ
          (if slot = slot ∧ (first.work slot).read ≠ Γ.blank then .right else idleDir
            (first.work slot).read) =
        (frame.setWork slot (binaryWordCursor word (min (position + 1) word.length))).work slot
      by_cases inside : position < word.length
      · have move : (first.work slot).read ≠ Γ.blank := fun e => (Nat.ne_of_lt inside) (reads.mp e)
        rw [ite_eq_left ⟨rfl, move⟩, Tape.writeAndMove, write_readBack _ (firstParked.2.1
          slot).read_ne_start,
          selected, Nat.min_eq_left (by omega : position + 1 ≤ word.length),
            MachineTapes.setWork_at]
        rfl
      · have atEnd : position = word.length := by omega
        rw [ite_eq_right (fun h => h.2 (reads.mpr atEnd)),
          Tape.writeAndMove_readBack_idle_of_ne_start _ (firstParked.2.1 slot).read_ne_start,
          selected, atEnd, Nat.min_eq_right (by omega : word.length ≤ word.length + 1),
          MachineTapes.setWork_at]
    · change (first.work i).writeAndMove (readBackWrite (first.work i).read).toΓ
        (if i = slot ∧ (first.work i).read ≠ Γ.blank then .right else idleDir (first.work i).read) =
        (frame.setWork slot (binaryWordCursor word (min (position + 1) word.length))).work i
      rw [ite_eq_right (fun chosen => target chosen.1),
        Tape.writeAndMove_readBack_idle_of_ne_start _ (firstParked.2.1 i).read_ne_start]
      exact (MachineTapes.setWork_elsewhere _ target _).trans
        (MachineTapes.setWork_elsewhere _ target _).symm
  · exact Tape.writeAndMove_readBack_idle_of_ne_start _ parked.2.2.read_ne_start

private theorem seekBinaryEnd_trace {n : ℕ} (slot : Fin n) (frame : MachineTapes n)
    (parked : frame.Parked) (word : List Bool) (position : ℕ) (below : position ≤ word.length) :
    (seekBinaryEndTM slot).reachesIn (word.length - position + 1)
      ((frame.setWork slot (binaryWordCursor word position)).atState false)
      ((frame.setWork slot (binaryWordCursor word word.length)).atState true) := by
  have step := seekBinaryEnd_step slot frame parked word position below
  by_cases more : position < word.length
  · rw [Nat.min_eq_left (by omega), decide_eq_false (Nat.ne_of_lt more)] at step
    rw [show word.length - position + 1 = (word.length - (position + 1) + 1) + 1 by omega]
    exact .step step (seekBinaryEnd_trace slot frame parked word (position + 1) (by omega))
  · have last : position = word.length := by omega
    subst position
    rw [Nat.min_eq_right (by omega), decide_eq_true rfl] at step
    simp only [Nat.sub_self, Nat.zero_add]
    exact .step step .zero
termination_by word.length - position

/-- A bounded seek stops at the append position with all other registers unchanged. -/
theorem seekBinaryEnd_between {n inputLength cap : ℕ} (slot : Fin n) (frame : MachineTapes n)
    (ready : RegisterFrameReady frame inputLength cap) (word : List Bool)
    (stored : frame.work slot = registerWord word) (room : word.length + 1 ≤ cap) :
    let finish := frame.setWork slot (binaryWordCursor word word.length)
    WorkspaceBetween (seekBinaryEndTM slot) frame finish inputLength (2 * cap) ∧
      RegisterFrameReady finish inputLength cap := by
  let machine := seekBinaryEndTM slot
  let finish := frame.setWork slot (binaryWordCursor word word.length)
  have startEq : frame.setWork slot (binaryWordCursor word 0) = frame := by
    refine MachineTapes.ext_work rfl (fun i => ?_) rfl
    by_cases same : i = slot
    · subst i
      rw [MachineTapes.setWork_at, stored]
      rfl
    · exact MachineTapes.setWork_elsewhere _ same _
  have trace := seekBinaryEnd_trace slot frame ready.parked word 0 (Nat.zero_le _)
  rw [Nat.sub_zero, startEq] at trace
  have scope : (frame.atState machine.qstart).WithinDecisionSpace inputLength cap :=
    frame.within _ ready.fits ready.inputHead (by rw [ready.outputBlank]; rfl)
  have safeWindow := reaches_window_of_timed_finish scope trace (by rfl : machine.halted
    (finish.atState true))
  have safe : WorkspaceBetween machine frame finish inputLength (2 * cap) :=
    ⟨fun cfg hs => decisionWindow_mono (safeWindow cfg hs) (by omega), _, trace⟩
  have endpoint : RegisterFrameReady finish inputLength cap := by
    refine ⟨frame.setWork_parked ready.parked (binaryWordCursor_parked word _),
      ready.markers.setWork slot _ (binaryWordCursor_invariant _ _),
      ready.fits.setWork slot _ room (fun i outside => ?_), ready.inputHead, ready.outputBlank⟩
    change (registerWord word).cells i = Γ.blank
    rw [← stored]
    exact (ready.fits slot).2 i outside
  exact ⟨safe, endpoint⟩

end RelativizedClasses
