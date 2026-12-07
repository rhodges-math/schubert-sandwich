import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Padding.Budget
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.ConcatenateRegisters
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.EmitRegisterCode

/-! # The padded dimensions writer expands only the new width field -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Three borrowed inputs precede the binary exponent, unary clock, and output word. -/
noncomputable abbrev paddedDimensionsTapeCount (power : ℕ) : ℕ :=
  6 + ((paddedDirectoryExponentField power).writer.workCount + 2)

private noncomputable abbrev dimLive (power : ℕ) : Fin 6 ↪ Fin (paddedDimensionsTapeCount power) :=
  tapeSlice 0 _ _ (by unfold paddedDimensionsTapeCount; omega)

private noncomputable abbrev dimClock (power : ℕ) : Fin 2 ↪ Fin (paddedDimensionsTapeCount power) :=
  tapeSlice 3 _ _ (by unfold paddedDimensionsTapeCount; omega)

private noncomputable abbrev dimPrivate (power : ℕ) : Fin ((paddedDirectoryExponentField
    power).writer.workCount + 2) ↪
    Fin (paddedDimensionsTapeCount power) :=
  tapeSlice 6 _ _ le_rfl

private noncomputable abbrev dimRadix (power : ℕ) : Fin 3 ↪ Fin (paddedDimensionsTapeCount power) :=
  (registerTriple (2 : Fin 6) 4 5 (by decide) (by decide) (by decide)).trans (dimLive power)

/-- Write the old compact prefix and append the new power-of-two width. -/
noncomputable def paddedDimensionsTM (power : ℕ) : TM (paddedDimensionsTapeCount power) :=
  let l := dimLive power
  seqTM (writeClockFieldTM (paddedDirectoryExponentField power).writer (l 0)
      (dimPrivate power) (dimClock power))
    (seqTM (embedWorkTM binaryShiftTM (dimRadix power))
      (seqTM (concatenateRegistersTM (l 5) (l 1)) (emitRegisterCodeTM [] (l 1))))

private theorem dimLive_notPrivate (power : ℕ) (i : Fin 6) :
    dimLive power i ∉ Set.range (dimPrivate power) := by
  intro inside
  have low := ((mem_tapeSlice _ _).mp inside).1
  change 6 ≤ 0 + i.val at low
  have high := i.isLt
  omega

private theorem dimLive_notClock (power : ℕ) (i : Fin 6) (outside : i.val < 3 ∨ 5 ≤ i.val) :
    dimLive power i ∉ Set.range (dimClock power) := by
  intro inside
  have low := (mem_tapeSlice (show 3 + 2 ≤ paddedDimensionsTapeCount power by
    unfold paddedDimensionsTapeCount; omega) _).mp inside
  change 3 ≤ 0 + i.val ∧ 0 + i.val < 3 + 2 at low
  omega

/-- The complete dimensions response uses linear workspace in the padded allowance. -/
theorem paddedDimensions_between (power base : ℕ) (dimPrefix : List Bool) {inputLength cap : ℕ}
    (first : MachineTapes (paddedDimensionsTapeCount power))
    (ready : RegisterFrameReady first inputLength cap)
    (storedBase : first.work (dimLive power 0) = registerWord base.bits)
    (storedPrefix : first.work (dimLive power 1) = registerWord dimPrefix)
    (storedOne : first.work (dimLive power 2) = registerWord [true])
    (blank : ∀ i, 3 ≤ i.val → first.work i = parkedBlank)
    (time : (paddedDirectoryExponentField power).cost base.bits cap)
    (room : dimPrefix.length + base ^ (power + 1) + 3 ≤ cap) :
    ∃ finish, WorkspaceBetween (paddedDimensionsTM power) first finish inputLength (4 * cap + 5) ∧
      finish.Parked ∧ finish.output.HasOutput
        (dimPrefix ++ List.replicate (base ^ (power + 1)) false ++ [true]) := by
  let l := dimLive power
  let radix := base ^ (power + 1)
  let clock := List.replicate radix true
  let widthBits := List.replicate radix false ++ [true]
  let output := dimPrefix ++ widthBits
  let exponent := paddedDirectoryExponentField power
  have readyClock (j : Fin 2) : first.work (dimClock power j) = parkedBlank :=
    blank _ (by change 3 ≤ 3 + j.val; omega)
  obtain ⟨expanded, step, expandedReady, _, result, keep⟩ := writeClockField_between exponent.writer
    (l 0) (dimPrivate power) (dimClock power)
    (dimLive_notPrivate power 0)
    (fun j => by
      have slot : dimClock power j = l ⟨3 + j.val, by have h := j.isLt; omega⟩ := by
        apply Fin.ext
        change 3 + j.val = 0 + (3 + j.val)
        omega
      rw [slot]
      exact dimLive_notPrivate power _)
    first ready base.bits storedBase
    (fun j => blank _ (by change 3 ≤ 6 + j.val; omega)) readyClock time.1 time.2.1 (time.2.2 rfl)
  have original (i : Fin 6) (outside : i.val < 3 ∨ 5 ≤ i.val) :
      expanded.work (l i) = first.work (l i) :=
    keep _ (dimLive_notPrivate power i) (dimLive_notClock power i outside)
  have unary : expanded.work (l 4) = registerWord clock := by
    exact result.trans (congrArg registerWord (paddedDirectoryExponentField_output power base))
  have fresh : expanded.work (l 5) = parkedBlank :=
    (original 5 (Or.inr (by decide))).trans (blank _ (by change 3 ≤ 0 + 5; decide))
  let shifted := expanded.setWork (l 5) (registerWord widthBits)
  have shift := arithmeticShift_placed (dimRadix power) expanded expandedReady [true] clock
    ((original 2 (Or.inl (by decide))).trans storedOne) unary fresh
    (by simp only [clock, List.length_replicate, List.length_singleton]; omega)
  have widthSlot : dimRadix power 2 = l 5 := rfl
  have clockLength : clock.length = radix := List.length_replicate
  have shiftChecked : WorkspaceBetween (embedWorkTM binaryShiftTM (dimRadix power)) expanded
      shifted inputLength (4 * cap + 2) ∧ RegisterFrameReady shifted inputLength cap := by
    simpa only [widthSlot, clockLength, shifted, widthBits] using shift
  have keepPrefix : shifted.work (l 1) = registerWord dimPrefix :=
    (MachineTapes.setWork_elsewhere _ (fun eq => (by decide : (1 : Fin 6) ≠ 5) (l.injective
      eq)) _).trans
      ((original 1 (Or.inl (by decide))).trans storedPrefix)
  let joined := shifted.setWork (l 1) (registerWord output)
  have different : l 5 ≠ l 1 := fun eq => (by decide : (5 : Fin 6) ≠ 1) (l.injective eq)
  have join := concatenateRegisters_between different shifted shiftChecked.2 dimPrefix widthBits
    keepPrefix (MachineTapes.setWork_at _ _ _)
    (by
      simp only [widthBits, List.length_append, List.length_replicate, List.length_singleton]
      omega)
  obtain ⟨finish, emit, parked, value⟩ := emitRegisterCode_between joined join.2 [] output (l 1)
    (MachineTapes.setWork_at _ _ _) (by omega)
  have fitsEmit : cap + ([] : List Bool).length + output.length + 1 ≤ 4 * cap + 5 := by
    simp only [output, widthBits, List.length_nil, List.length_append, List.length_replicate,
      List.length_singleton, Nat.add_zero]
    omega
  have all := step.seq_parked (by omega) (ready.markers.cfg _) expandedReady.parked
    (WorkspaceBetween.seq_parked (by omega) (expandedReady.markers.cfg _) shiftChecked.2.parked
      (shiftChecked.1.mono (by omega))
      (WorkspaceBetween.seq_parked (by omega) (shiftChecked.2.markers.cfg _) join.2.parked
        (join.1.mono (by omega)) (emit.mono fitsEmit)))
  refine ⟨finish, all.mono (by omega), parked, ?_⟩
  simpa only [output, widthBits, List.nil_append, List.append_assoc] using value

end RelativizedClasses
