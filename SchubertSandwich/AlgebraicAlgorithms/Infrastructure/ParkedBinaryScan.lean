import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Binary.CursorFrames
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.RewindRegisters
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.EmbeddedTapeBoundaries
import Mathlib.Tactic.FinCases

/-! # Preserving operand registers across a binary scan -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- A local scan leaves its source and result parked at their first digit. -/
def parkedBinaryScanTM {State : Type} [DecidableEq State] [Fintype State]
    (step : State → Bool → Bool → State × Bool) (initial : State) : TM 3 :=
  seqTM (binaryRegisterScanTM step initial) (rewindRegistersTM 0 [1, 2])

private theorem scanCursor_frame_fits (word : List Bool) (index capacity : ℕ)
    (head : index + 1 ≤ capacity) (length : word.length ≤ capacity) :
    (binaryWordCursor word index).head ≤ capacity ∧
      ∀ j, capacity < j → (binaryWordCursor word index).cells j = Γ.blank :=
  ⟨head, fun j beyond => registerWord_blank_after j (by omega)⟩

private theorem rewindScanFrame (input output : Tape) (left right result : List Bool)
    (index : ℕ) :
    rewindRegistersFrame [0, 1, 2] (binaryRegisterScanFrame input output left right result
      index index) =
      (binaryRegisterScanFrame input output left right result 0 0).rewindAt 2 := by
  refine MachineTapes.ext_work ?_ ?_ ?_
  · rfl
  · intro i
    fin_cases i <;>
      simp [rewindRegistersFrame, MachineTapes.rewindAt, MachineTapes.setWork,
      Function.update, binaryRegisterScanFrame, binaryWordCursor]
  · rfl

/-- A scan followed by three rewinds keeps the original operands and their exact result. -/
theorem parkedBinaryScan_between {State : Type} [DecidableEq State] [Fintype State]
    (step : State → Bool → Bool → State × Bool) (initial : State)
    (input : Tape) (inputParked : Parked input) (inputMarker : input.StartInvariant)
    (inputLength capacity : ℕ) (inputHead : input.head ≤ inputLength + 1)
    (left right : List Bool) (leftFit : left.length + 2 ≤ capacity)
    (rightFit : right.length + 2 ≤ capacity) :
    let start : MachineTapes 3 :=
      ⟨input, fun i => if i = 0 then registerWord left
        else if i = 1 then registerWord right else parkedBlank, parkedBlank⟩
    let finish : MachineTapes 3 :=
      ⟨input, fun i => if i = 0 then registerWord left
        else if i = 1 then registerWord right else registerWord (binaryZipScan step initial
          left right),
        parkedBlank⟩
    WorkspaceBetween (parkedBinaryScanTM step initial) start finish inputLength
        (2 * capacity + 2) ∧ RegisterFrameReady finish inputLength capacity := by
  let result := binaryZipScan step initial left right
  let start := binaryRegisterScanFrame input parkedBlank left right [] 0 0
  let after := binaryRegisterScanFrame input parkedBlank left right result right.length right.length
  have resultWidth : result.length = right.length := binaryZipScan_length ..
  have middle : RegisterFrameReady after inputLength capacity := by
    refine ⟨⟨inputParked, fun i => ?_, parked_parkedBlank⟩,
      ⟨inputMarker, fun i => ?_, startInvariant_initNil.move .right⟩,
      fun i => ?_, inputHead, rfl⟩
    · fin_cases i <;> apply binaryWordCursor_parked
    · fin_cases i <;> apply binaryWordCursor_invariant
    · fin_cases i
      · exact scanCursor_frame_fits left right.length capacity (by omega) (by omega)
      · exact scanCursor_frame_fits right right.length capacity (by omega) (by omega)
      · exact scanCursor_frame_fits result result.length capacity (by omega) (by omega)
  have startMarker : start.Markers := by
    refine ⟨inputMarker, fun i => ?_, startInvariant_initNil.move .right⟩
    fin_cases i <;> apply binaryWordCursor_invariant
  have scan := binaryRegisterScan_between step initial input parkedBlank inputParked
    parked_parkedBlank inputLength inputHead rfl left right
  obtain ⟨rewinds, ready⟩ :=
    rewindRegisters_between 0 [1, 2] after middle (by omega : 1 ≤ capacity)
  have ending :
      rewindRegistersFrame [0, 1, 2] after =
        ⟨input, fun i => if i = 0 then registerWord left
          else if i = 1 then registerWord right else registerWord result, parkedBlank⟩ := by
    rw [rewindScanFrame]
    refine MachineTapes.ext_work ?_ ?_ ?_
    · rfl
    · intro i
      fin_cases i
      · exact MachineTapes.setWork_elsewhere _ (by decide : (0 : Fin 3) ≠ 2) _
      · exact MachineTapes.setWork_elsewhere _ (by decide : (1 : Fin 3) ≠ 2) _
      · exact MachineTapes.setWork_at _ _ _
    · rfl
  rw [ending] at rewinds ready
  exact ⟨(scan.mono (by omega : right.length + 2 ≤ 2 * capacity + 2)).seq_parked
    (by omega) (startMarker.cfg _) middle.parked rewinds, ready⟩

end RelativizedClasses
