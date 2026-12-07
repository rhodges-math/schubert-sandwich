import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Binary.RegisterScan
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.RewindRegisters
import Mathlib.Tactic.FinCases

/-! # Moving and rewinding the head of a packed word -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- A cursor has the original word's sentinel and exactly the same contents. -/
theorem binaryWordCursor_invariant (word : List Bool) (index : ℕ) :
    (binaryWordCursor word index).StartInvariant :=
  registerWord_invariant word

/-- A cursor at any data cell is parked, even beyond the last digit. -/
theorem binaryWordCursor_parked (word : List Bool) (index : ℕ) :
    Parked (binaryWordCursor word index) :=
  ⟨by change 1 ≤ index + 1; omega, (binaryWordCursor_invariant word index).2⟩

/-- The remaining data is the suffix obtained by dropping the preceding positions. -/
theorem binaryWordCursor_suffix (word : List Bool) (index : ℕ) :
    (binaryWordCursor word index).HasBinarySuffix (word.drop index) := by
  refine ⟨(binaryWordCursor_parked word index).1, fun i inside => ?_, ?_,
    (binaryWordCursor_parked word index).2⟩
  · rw [List.getElem_drop]
    have inner : index + i < word.length := by
      simp only [List.length_drop] at inside
      omega
    have h := Tape.init_ofBool_cells_lt word (index + i) inner
    change (registerWord word).cells (index + 1 + i) = _
    simpa only [registerWord, Tape.move_cells, show index + 1 + i = index + i + 1 by omega] using h
  · have outside : word.length ≤ index + (word.drop index).length := by
      simp only [List.length_drop]
      omega
    have h := Tape.init_ofBool_cells_ge word (index + (word.drop index).length) outside
    change (registerWord word).cells (index + 1 + (word.drop index).length) = _
    simpa only [registerWord, Tape.move_cells, show index + 1 + (word.drop index).length =
      index + (word.drop index).length + 1 by omega] using h

/-- The cursor at the first blank is a completed output prefix. -/
theorem binaryWordCursor_prefix (word : List Bool) :
    (binaryWordCursor word word.length).HasBinaryPrefix word := by
  exact ⟨rfl, fun i h => Tape.init_ofBool_cells_lt word i h,
    fun i h => Tape.init_ofBool_cells_ge word i h⟩

/-- A three-register cursor arrangement fits when its words and all three heads fit. -/
theorem binaryRegisterScanFrame_ready (input : Tape) (left right result : List Bool)
    (i j inputLength cap : ℕ) (inputParked : Parked input)
    (inputMarker : input.StartInvariant) (inputHead : input.head ≤ inputLength + 1)
    (leftFit : left.length ≤ cap) (rightFit : right.length ≤ cap) (resultFit : result.length + 1
      ≤ cap)
    (leftHead : i + 1 ≤ cap) (rightHead : j + 1 ≤ cap) :
    RegisterFrameReady (binaryRegisterScanFrame input parkedBlank left right result i j)
      inputLength cap := by
  refine ⟨⟨inputParked, fun slot => ?_, parked_parkedBlank⟩,
    ⟨inputMarker, fun slot => ?_, startInvariant_initNil.move .right⟩,
    fun slot => ?_, inputHead, rfl⟩
  · fin_cases slot <;> apply binaryWordCursor_parked
  · fin_cases slot <;> apply binaryWordCursor_invariant
  · have fits (word : List Bool) (address : ℕ) (len : word.length ≤ cap) (head : address + 1
    ≤ cap) :
        (binaryWordCursor word address).head ≤ cap ∧
          ∀ place, cap < place → (binaryWordCursor word address).cells place = Γ.blank :=
      ⟨head, fun place farther => registerWord_blank_after place (by omega)⟩
    fin_cases slot
    · exact fits left i leftFit leftHead
    · exact fits right j rightFit rightHead
    · exact fits result result.length (by omega) resultFit

end RelativizedClasses
