import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.PackedOperandPlacement
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Arithmetic.ClockPlacement
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.RegisterWordCopy

/-! # Filling one arithmetic control field from the retained shape word -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Compute a short field on a private copy of the shared shape register. -/
noncomputable def writeShortFieldTM {n : ℕ} {f : List Bool → List Bool}
    (op : RegisterTransform f) (shape destination : Fin n)
    (privateSlots : Fin (op.workCount + 2) ↪ Fin n) : TM n :=
  seqTM (appendAndParkTM shape (privateSlots (callbackInputTape op.workCount)))
    (transformRegisterTM op privateSlots destination)

/-- Writing one compact field retains the shape and every unrelated argument register. -/
theorem writeShortField_between {n inputLength capacity : ℕ} {f : List Bool → List Bool}
    (op : RegisterTransform f) (shape destination : Fin n)
    (privateSlots : Fin (op.workCount + 2) ↪ Fin n)
    (shapeOutside : shape ∉ Set.range privateSlots) (destOutside : destination ∉ Set.range
      privateSlots)
    (frame : MachineTapes n) (ready : RegisterFrameReady frame inputLength capacity)
    (code : List Bool) (stored : frame.work shape = registerWord code)
    (scratchBlank : ∀ i, frame.work (privateSlots i) = parkedBlank)
    (destBlank : frame.work destination = parkedBlank)
    (fits : code.length + 1 ≤ capacity)
    (time : 1 + op.timeBound.eval code.length ≤ capacity) :
    ∃ finish, WorkspaceBetween (writeShortFieldTM op shape destination privateSlots) frame finish
      inputLength (4 * capacity + 5) ∧ RegisterFrameReady finish inputLength capacity ∧
      finish.input = frame.input ∧ finish.work destination = registerWord (f code) ∧
      (∀ i, i ∉ Set.range privateSlots → i ≠ destination → finish.work i = frame.work i) := by
  let argument := privateSlots (callbackInputTape op.workCount)
  let next := frame.setWork argument (registerWord code)
  have inside : argument ∈ Set.range privateSlots := Set.mem_range_self _
  have shapeApart : shape ≠ argument := fun eq => shapeOutside (eq.symm ▸ inside)
  have destApart : destination ≠ argument := fun eq => destOutside (eq.symm ▸ inside)
  have copy := copyRegisterWord_between frame ready shapeApart code stored
    (scratchBlank (callbackInputTape op.workCount)) fits
  have spare (i : Fin (op.workCount + 2)) (neq : i ≠ callbackInputTape op.workCount) :
      next.work (privateSlots i) = parkedBlank := by
    have active : privateSlots i ≠ argument := fun eq => neq (privateSlots.injective eq)
    rw [show next.work (privateSlots i) = frame.work (privateSlots i) from
      MachineTapes.setWork_elsewhere _ active _]
    exact scratchBlank i
  have outputRoom : (f code).length + 1 ≤ capacity := by
    have h := op.computes.output_length_le code
    omega
  have target : next.work destination = parkedBlank :=
    (MachineTapes.setWork_elsewhere _ destApart _).trans destBlank
  obtain ⟨finish, transformed, settled, input, answer, _, outside⟩ :=
    registerTransform_placed op privateSlots destination destOutside next copy.2 code
      (MachineTapes.setWork_at _ _ _) spare target (by omega) time outputRoom
  have run := (copy.1.mono (by omega : 4 * capacity + 2 ≤ 4 * capacity + 5)).seq_parked
    (by omega) (ready.markers.cfg _) copy.2.parked (transformed.mono (by omega))
  refine ⟨finish, run, settled, input, answer, fun i external different => ?_⟩
  exact (outside i external different).trans
    (MachineTapes.setWork_elsewhere _ (fun eq => external ⟨callbackInputTape op.workCount,
      eq.symm⟩) _)

/-- Compute a compact length and then expand it into its parked unary width register. -/
noncomputable def writeClockFieldTM {n : ℕ} {f : List Bool → List Bool}
    (op : RegisterTransform f) (shape : Fin n) (scratch : Fin (op.workCount + 2) ↪ Fin n)
    (output : Fin 2 ↪ Fin n) : TM n :=
  seqTM (writeShortFieldTM op shape (output 0) scratch)
    (embedWorkTM prepareUnaryRegisterTM output)

/-- The short stage and its expansion fit one linear window once the length is known. -/
theorem writeClockField_between {n inputLength capacity : ℕ} {f : List Bool → List Bool}
    (op : RegisterTransform f) (shape : Fin n) (scratch : Fin (op.workCount + 2) ↪ Fin n)
    (output : Fin 2 ↪ Fin n) (shapeOutside : shape ∉ Set.range scratch)
    (outOutside : ∀ i, output i ∉ Set.range scratch)
    (frame : MachineTapes n) (ready : RegisterFrameReady frame inputLength capacity)
    (code : List Bool) (stored : frame.work shape = registerWord code)
    (scratchBlank : ∀ i, frame.work (scratch i) = parkedBlank)
    (outBlank : ∀ i, frame.work (output i) = parkedBlank)
    (fits : code.length + 1 ≤ capacity)
    (time : 1 + op.timeBound.eval code.length ≤ capacity)
    (expansion : 2 * (Nat.fromBitsLE (f code) + (f code).length + 4) + 2 ≤ capacity) :
    ∃ finish, WorkspaceBetween (writeClockFieldTM op shape scratch output) frame finish
      inputLength (4 * capacity + 5) ∧ RegisterFrameReady finish inputLength capacity ∧
      finish.input = frame.input ∧
      finish.work (output 1) = registerWord (List.replicate (Nat.fromBitsLE (f code)) true) ∧
      (∀ i, i ∉ Set.range scratch → i ∉ Set.range output → finish.work i = frame.work i) := by
  obtain ⟨middle, write, storedFrame, keptInput, prepared, saved⟩ :=
    writeShortField_between op shape (output 0) scratch shapeOutside (outOutside 0)
      frame ready code stored scratchBlank (outBlank 0) fits time
  have other : output 1 ≠ output 0 := fun eq =>
    (by decide : (1 : Fin 2) ≠ 0) (output.injective eq)
  have dest : middle.work (output 1) = parkedBlank :=
    (saved _ (outOutside 1) other).trans (outBlank 1)
  obtain ⟨finish, expand, settled, input, lengthWord, outside⟩ :=
    unaryClock_placed output middle storedFrame (f code) prepared dest expansion
  have run := write.seq_parked (by omega) (ready.markers.cfg _) storedFrame.parked
    (expand.mono (by omega))
  refine ⟨finish, run, settled, input.trans keptInput, lengthWord, fun i ext spare => ?_⟩
  exact (outside i spare).trans (saved i ext (fun eq => spare ⟨0, eq.symm⟩))

end RelativizedClasses
