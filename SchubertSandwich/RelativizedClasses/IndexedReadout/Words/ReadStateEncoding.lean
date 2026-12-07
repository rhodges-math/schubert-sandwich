import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.ParallelReadTrace

/-! # Compact words for indexed circuit evaluation -/

namespace RelativizedClasses

open Complexity

/-- A pushed frame occupies one delimited entry before the previous stack word. -/
theorem parallelStackCode_cons {width : ℕ} (frame : ParallelReadFrame width)
    (stack : List (ParallelReadFrame width)) :
    parallelStackCode (frame :: stack) = pair frame.code (parallelStackCode stack) := by
  simp [parallelStackCode, pair]

/-- A wire request carries its layer, its address, and the still-pending stack. -/
def ParallelReadState.code {width : ℕ} : ParallelReadState width → List Bool
  | .read layer wire stack =>
    false :: pair layer.bits (pair wire.val.bits (parallelStackCode stack))
  | .ret value stack => true :: value :: parallelStackCode stack

/-- Test whether the word is the final output bit rather than an unfinished calculation. -/
def finalReadoutWord (word : List Bool) : Bool :=
  word[0]?.getD false && word.length == 2

/-- The final word is precisely a returned bit with no continuation. -/
theorem finalReadoutWord_code {width : ℕ} (state : ParallelReadState width) :
    finalReadoutWord state.code = true ↔ ∃ value : Bool, state = .ret value [] := by
  cases state with
  | read layer wire stack => simp [finalReadoutWord, ParallelReadState.code]
  | ret value stack =>
    cases stack with
    | nil => simp [finalReadoutWord, ParallelReadState.code, parallelStackCode]
    | cons frame stack =>
      simp only [finalReadoutWord, ParallelReadState.code, List.getElem?_cons_zero,
        Option.getD_some,
        Bool.true_and, List.length_cons, beq_iff_eq, parallelStackCode_cons, pair_length]
      simp

/-- State code length is bounded by the active address and the compact pending frames. -/
theorem ParallelReadState.code_length_le {width depth : ℕ} (state : ParallelReadState width)
    (addresses : state.LayersFit depth) :
    state.code.length ≤ (state.stackLength + 1) * (12 + 4 * depth.size + 2 * width.size) := by
  cases state with
  | read layer wire stack =>
    obtain ⟨layerBound, stackBound⟩ := addresses
    have hLayer := Nat.size_le_size layerBound
    have hWire := Nat.size_le_size wire.isLt.le
    have hStack := parallelStackCode_length_le stack stackBound
    simp only [code, stackLength, List.length_cons, pair_length, Nat.size_eq_bits_len,
      Nat.add_mul, Nat.one_mul]
    omega
  | ret value stack =>
    have hStack := parallelStackCode_length_le stack addresses
    simp only [code, stackLength, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

end RelativizedClasses
