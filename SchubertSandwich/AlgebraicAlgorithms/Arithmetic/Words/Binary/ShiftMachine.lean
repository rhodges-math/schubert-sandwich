import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Binary.CursorFrames
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.ParkedRegisterAppend

/-! # Shifting a little-endian operand within a linear register budget -/

namespace RelativizedClasses

open Complexity Complexity.TM

private def shiftPadDigit (_ : Unit) (_ _ : Bool) : Unit × Bool := ((), false)

private theorem shiftPad_digits (left right : List Bool) :
    binaryZipScan shiftPadDigit () left right = List.replicate right.length false := by
  induction right generalizing left with
  | nil => rfl
  | cons bit tail ih => simp only [binaryZipScan, shiftPadDigit, ih, List.length_cons,
      List.replicate_succ]

/-- Write one zero per clock digit, append the operand, and restore all three heads. -/
def binaryShiftTM : TM 3 :=
  seqTM (binaryRegisterScanTM shiftPadDigit ())
    (seqTM (rewindWorkTM 0) (seqTM (appendAndParkTM 0 2) (rewindWorkTM 1)))

/-- The shift adds the clock's length as low zeros, preserving the operand and the clock. -/
theorem binaryShift_between (input : Tape) (operand clock : List Bool)
    (inputLength capacity : ℕ) (inputParked : Parked input) (inputMarker : input.StartInvariant)
    (inputHead : input.head ≤ inputLength + 1)
    (opFit : operand.length + 2 ≤ capacity) (clockFit : clock.length + 2 ≤ capacity) :
    let start : MachineTapes 3 :=
      ⟨input, fun i => if i = 0 then registerWord operand
        else if i = 1 then registerWord clock else parkedBlank, parkedBlank⟩
    let finish : MachineTapes 3 :=
      ⟨input, fun i => if i = 0 then registerWord operand
        else if i = 1 then registerWord clock else
          registerWord (List.replicate clock.length false ++ operand), parkedBlank⟩
    WorkspaceBetween binaryShiftTM start finish inputLength (4 * capacity + 2) ∧
      RegisterFrameReady finish inputLength (2 * capacity) := by
  let pad := List.replicate clock.length false
  let start := binaryRegisterScanFrame input parkedBlank operand clock [] 0 0
  let middle := binaryRegisterScanFrame input parkedBlank operand clock pad clock.length
    clock.length
  let first := middle.rewindAt 0
  let second := (first.rewindAt 0).setWork 2 (registerWord (pad ++ operand))
  let last := second.rewindAt 1
  let finish : MachineTapes 3 :=
    ⟨input, fun i => if i = 0 then registerWord operand
      else if i = 1 then registerWord clock else registerWord (pad ++ operand), parkedBlank⟩
  have padLen : pad.length = clock.length := List.length_replicate
  have startReady : RegisterFrameReady start inputLength capacity :=
    binaryRegisterScanFrame_ready _ _ _ _ _ _ _ _ inputParked inputMarker inputHead
      (by omega) (by omega) (by simp; omega) (by omega) (by omega)
  have middleReady : RegisterFrameReady middle inputLength capacity :=
    binaryRegisterScanFrame_ready _ _ _ _ _ _ _ _ inputParked inputMarker inputHead
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have scan := binaryRegisterScan_between shiftPadDigit () input parkedBlank inputParked
    parked_parkedBlank inputLength inputHead rfl operand clock
  dsimp only at scan
  rw [shiftPad_digits] at scan
  have firstReady : RegisterFrameReady first inputLength capacity :=
    middleReady.rewindAt (by omega) 0
  have unwind := rewindWorkTM_between 0 middle inputLength capacity middleReady.parked
    (middleReady.markers.2.1 0) (middle.within _ middleReady.fits inputHead rfl)
  have readOperand : (first.work 0).HasBinarySuffix operand := by
    change ((middle.setWork 0 _).work 0).HasBinarySuffix operand
    rw [MachineTapes.setWork_at]
    exact binaryWordCursor_suffix operand 0
  have blanks : (first.work 2).HasBinaryPrefix pad := by
    rw [show first.work 2 = middle.work 2 from
      MachineTapes.setWork_elsewhere _ (by decide : (2 : Fin 3) ≠ 0) _]
    exact binaryWordCursor_prefix pad
  have append := appendAndPark_between (by decide : (0 : Fin 3) ≠ 2) first firstReady
    readOperand blanks
  have secondReady : RegisterFrameReady second inputLength (2 * capacity) :=
    append.2.mono (by omega)
  have finishReady := secondReady.rewindAt (by omega : 1 ≤ 2 * capacity) 1
  have final := rewindWorkTM_between 1 second inputLength (2 * capacity) secondReady.parked
    (secondReady.markers.2.1 1) (second.within _ secondReady.fits inputHead rfl)
  have endEq : last = finish := by
    refine MachineTapes.ext_work ?_ ?_ ?_
    · rfl
    · intro i
      fin_cases i <;>
        simp [last, finish, second, first, middle, MachineTapes.rewindAt, MachineTapes.setWork,
          Function.update, binaryRegisterScanFrame, binaryWordCursor, registerWord] <;> rfl
    · rfl
  change WorkspaceBetween _ second last inputLength _ at final
  change RegisterFrameReady last inputLength (2 * capacity) at finishReady
  rw [endEq] at final finishReady
  have shifted : WorkspaceBetween (appendAndParkTM 0 2) first second inputLength
      (4 * capacity + 2) := append.1.mono (by omega)
  have restored : WorkspaceBetween (rewindWorkTM 0) middle first inputLength
      (4 * capacity + 2) := unwind.mono (by omega)
  have joined := (scan.mono (by omega : clock.length + 2 ≤ 4 * capacity + 2)).seq_parked
    (by omega) (startReady.markers.cfg _) middleReady.parked (restored.seq_parked (by omega)
      (middleReady.markers.cfg _) firstReady.parked
      (shifted.seq_parked (by omega) (firstReady.markers.cfg _) secondReady.parked
        (final.mono (by omega))))
  exact ⟨joined, finishReady⟩

end RelativizedClasses
