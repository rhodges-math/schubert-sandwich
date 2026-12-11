import Complexitylib.Models.TuringMachine.Subroutines.CopyWorkOutput
import Complexitylib.Models.TuringMachine.Frame

/-! # Copying a work word to the output tape

The source starts at the first bit and is read through its first
blank. The machine writes each bit and advances both heads in
one transition.
-/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Copy one work tape to the ordinary output tape. -/
def copyWorkToOutputTM {n : ℕ} (source : Fin n) : TM n where
  Q := TM.CopyPhase
  qstart := .copying
  qhalt := .done
  δ := fun state input work output => match state with
    | .copying =>
      if work source = Γ.blank then
        (.done, fun i => TM.readBackWrite (work i), TM.readBackWrite output,
          TM.idleDir input, fun i => TM.idleDir (work i), TM.idleDir output)
      else (.copying, fun i => TM.readBackWrite (work i), TM.readBackWrite (work source),
        TM.idleDir input, fun i => if i = source then .right else TM.idleDir (work i), .right)
    | .done => TM.allIdle .done input work output
  δ_right_of_start := by
    intro state input work output
    cases state with
    | copying =>
      dsimp only
      split
      · exact ⟨TM.idleDir_right_of_start, fun _ => TM.idleDir_right_of_start,
          TM.idleDir_right_of_start⟩
      · refine ⟨TM.idleDir_right_of_start, ?_, fun _ => rfl⟩
        intro i hi
        change (if i = source then Dir3.right else TM.idleDir (work i)) = Dir3.right
        by_cases hs : i = source
        · rw [ite_eq_left hs]
        · rw [ite_eq_right hs]
          exact TM.idleDir_right_of_start hi
    | done => exact TM.rightOfStart_allIdle input work output

private theorem copyWorkToOutput_loop {n : ℕ} (source : Fin n) (bits : List Bool)
    (origin : Tape) (hsource : origin.HasOutput bits) :
    ∀ rem i (c : Cfg n (copyWorkToOutputTM source).Q),
      rem = bits.length - i → i ≤ bits.length → c.state = TM.CopyPhase.copying →
      (c.work source).head = i + 1 → (c.work source).cells = origin.cells →
      c.output.HasBinaryPrefix (bits.take i) →
      ∃ final, (copyWorkToOutputTM source).reachesIn (rem + 1) c final ∧
        (copyWorkToOutputTM source).halted final ∧ final.output.HasBinaryPrefix bits := by
  intro rem
  induction rem with
  | zero =>
    intro i c hrem hi hstate hhead hcells hout
    obtain rfl : i = bits.length := by omega
    have hr : (c.work source).read = Γ.blank := by
      rw [Tape.read, hhead, hcells]
      exact hsource.2
    have hfull : c.output.HasBinaryPrefix bits := by simpa using hout
    have hn : c.output.read ≠ Γ.start := by rw [hfull.read_blank]; decide
    let next : Cfg n (copyWorkToOutputTM source).Q :=
      ⟨.done, TM.transitionInput c.input, (fun i => TM.transitionTape (c.work i)),
        TM.transitionTape c.output⟩
    have he : (copyWorkToOutputTM source).step c = some next := by
      simp [TM.step, copyWorkToOutputTM, hstate, hr, next, TM.transitionInput,
        TM.transitionTape]
    refine ⟨next, .step he .zero, rfl, ?_⟩
    change (TM.transitionTape c.output).HasBinaryPrefix bits
    rwa [TM.transitionTape_eq_self hn]
  | succ rem ih =>
    intro i c hrem hi hstate hhead hcells hout
    have hj : i < bits.length := by omega
    let bit := bits[i]'hj
    have hr : (c.work source).read = Γ.ofBool bit := by
      rw [Tape.read, hhead, hcells]
      exact hsource.1 i hj
    let next : Cfg n (copyWorkToOutputTM source).Q :=
      ⟨.copying, c.input.move (TM.idleDir c.input.read),
        (fun j => (c.work j).writeAndMove (TM.readBackWrite (c.work j).read).toΓ
          (if j = source then .right else TM.idleDir (c.work j).read)),
        c.output.writeAndMove (Γ.ofBool bit) .right⟩
    have hstep : (copyWorkToOutputTM source).step c = some next := by
      cases hb : bit <;> simp [TM.step, copyWorkToOutputTM, hstate, hr, hb, next, Γ.ofBool,
        TM.readBackWrite]
    have hnextHead : (next.work source).head = (i + 1) + 1 := by
      simp [next, Tape.writeAndMove, Tape.move, Tape.write_head, hhead]
    have hnextCells : (next.work source).cells = origin.cells := by
      have hn : (c.work source).read ≠ Γ.start := by
        rw [hr]
        exact Γ.ofBool_ne_start bit
      have hkeep := TM.tape_readBackWrite_preserves (c.work source) .right (Or.inr hn)
      simpa [next, hcells] using hkeep
    have hnextOutput : next.output.HasBinaryPrefix (bits.take (i + 1)) := by
      have hwrite := Tape.hasBinaryPrefix_write_bit bit hout
      simpa only [next, List.take_concat_get' bits i hj, bit] using hwrite
    obtain ⟨final, hrun, hhalt, hfinish⟩ :=
      ih (i + 1) next (by omega) (by omega) rfl hnextHead hnextCells hnextOutput
    exact ⟨final, .step hstep hrun, hhalt, hfinish⟩

/-- A work word is written to a parked output tape in exactly one step per bit plus one. -/
theorem copyWorkToOutputTM_hoareTime {n : ℕ} (source : Fin n) (bits : List Bool) :
    (copyWorkToOutputTM source).HoareTime
      (fun _ work out => (work source).head = 1 ∧ (work source).HasOutput bits ∧ out = parkedBlank)
      (fun _ _ out => out.HasOutput bits) (bits.length + 1) := by
  rintro inp work out ⟨hhead, hsource, rfl⟩
  have hblank : parkedBlank.HasBinaryPrefix [] := Tape.init_nil_move_right_hasBinaryPrefix_nil
  obtain ⟨final, hrun, hhalt, hfinish⟩ :=
    copyWorkToOutput_loop source bits (work source) hsource bits.length 0
      ⟨.copying, inp, work, parkedBlank⟩ (by simp) (Nat.zero_le _) rfl hhead rfl
      (by simpa using hblank)
  exact ⟨final, bits.length + 1, le_rfl, hrun, hhalt, hfinish.hasOutput⟩

end RelativizedClasses
