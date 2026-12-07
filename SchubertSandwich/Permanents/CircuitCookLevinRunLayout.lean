import SchubertSandwich.Permanents.CircuitCookLevinInitialization
import SchubertSandwich.Permanents.CircuitCookLevinStep

/-! # Consecutive layers for a bounded computation

The first layer initializes the configuration. Later layers have a common
width, with the last gate of each block carrying one configuration signal.
-/

namespace Permanents

open Complexity Complexity.SAT

/-- The assignment length after initializing and simulating the indicated number of steps. -/
def circuitRunWidth (machine : NTM 1) (positions inputs steps : ℕ) : ℕ :=
  inputs + (circuitSignalCount machine positions + 2) +
    steps * (circuitSignalCount machine positions * circuitStepStride machine positions)

/-- A step adds exactly one block of gates per configuration signal. -/
theorem circuitRunWidth_succ (machine : NTM 1) (positions inputs steps : ℕ) :
    circuitRunWidth machine positions inputs (steps + 1) =
      circuitRunWidth machine positions inputs steps +
        circuitSignalCount machine positions * circuitStepStride machine positions := by
  simp only [circuitRunWidth, Nat.succ_mul, Nat.add_assoc]

/-- The shared positive literal carrying true. -/
def circuitTrueWire (inputs : ℕ) : Lit := ⟨true, inputs⟩

/-- The shared positive literal carrying false. -/
def circuitFalseWire (inputs : ℕ) : Lit := ⟨true, inputs + 1⟩

/-- The positive wire carrying the indicated signal at a specified step. -/
noncomputable def circuitRunWire (machine : NTM 1) (positions inputs : ℕ)
    (signal : CircuitSignal machine.Q) : ℕ → Lit
  | 0 => ⟨true, inputs + (circuitSignalIndex machine positions signal + 2)⟩
  | steps + 1 =>
      ⟨true, circuitRunWidth machine positions inputs steps +
        (circuitSignalIndex machine positions signal + 1) * circuitStepStride machine positions - 1⟩

/-- A bounded configuration signal's wire occurs before the end of its layer. -/
theorem circuitRunWire_lt (machine : NTM 1) (positions inputs steps : ℕ)
    (signal : CircuitSignal machine.Q) (h : signal.inWindow positions) :
    (circuitRunWire machine positions inputs signal steps).var <
      circuitRunWidth machine positions inputs steps := by
  have hi := circuitSignalIndex_lt machine positions signal h
  cases steps with
  | zero =>
      simp only [circuitRunWire, circuitRunWidth, Nat.zero_mul, Nat.add_zero]
      omega
  | succ steps =>
      rw [circuitRunWire, circuitRunWidth_succ]
      have hle := Nat.mul_le_mul_right (circuitStepStride machine positions) (Nat.succ_le_of_lt hi)
      have hpos : 0 < (circuitSignalIndex machine positions signal + 1) *
          circuitStepStride machine positions :=
        Nat.mul_pos (Nat.succ_pos _) (by unfold circuitStepStride; exact Nat.succ_pos _)
      change circuitRunWidth machine positions inputs steps +
        (circuitSignalIndex machine positions signal + 1) *
          circuitStepStride machine positions - 1 <
        circuitRunWidth machine positions inputs steps +
          circuitSignalCount machine positions * circuitStepStride machine positions
      have hsum := hpos.trans_le
        (Nat.le_add_left _ (circuitRunWidth machine positions inputs steps))
      exact (Nat.sub_lt hsum (by decide)).trans_le (Nat.add_le_add_left hle _)

/-- The full gate list through the requested machine step. -/
noncomputable def circuitRunGates (machine : NTM 1) (positions : ℕ)
    (fixedInput : List Bool) (inputs : ℕ) : ℕ → List CircuitGate
  | 0 => circuitInitialGates machine positions fixedInput inputs
  | steps + 1 =>
      circuitRunGates machine positions fixedInput inputs steps ++
        circuitStep machine positions (circuitRunWidth machine positions inputs steps) false
          (circuitTrueWire inputs) (circuitFalseWire inputs)
          (fun signal => circuitRunWire machine positions inputs signal steps)

/-- The closed-form width agrees with the input and gate count of the run. -/
theorem circuitRunGates_width (machine : NTM 1) (positions : ℕ)
    (fixedInput : List Bool) (inputs steps : ℕ) :
    inputs + (circuitRunGates machine positions fixedInput inputs steps).length =
      circuitRunWidth machine positions inputs steps := by
  induction steps with
  | zero =>
      simp only [circuitRunGates, circuitInitialGates_length, circuitRunWidth,
        Nat.zero_mul, Nat.add_zero]
  | succ steps ih =>
      rw [circuitRunGates, List.length_append, circuitStep_length, ← Nat.add_assoc, ih,
        circuitRunWidth_succ]

/-- The number of gates before a later step is determined by the earlier layers. -/
theorem circuitRunGates_length (machine : NTM 1) (positions : ℕ)
    (fixedInput : List Bool) (inputs steps : ℕ) :
    (circuitRunGates machine positions fixedInput inputs steps).length =
      circuitSignalCount machine positions + 2 +
        steps * (circuitSignalCount machine positions * circuitStepStride machine positions) := by
  have h := circuitRunGates_width machine positions fixedInput inputs steps
  rw [circuitRunWidth] at h
  omega

/-- The earlier gate list is a prefix of any longer simulation. -/
theorem circuitRunGates_prefix (machine : NTM 1) (positions : ℕ)
    (fixedInput : List Bool) (inputs : ℕ) {i j : ℕ} (h : i ≤ j) :
    circuitRunGates machine positions fixedInput inputs i <+:
      circuitRunGates machine positions fixedInput inputs j := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih =>
      rw [circuitRunGates]
      exact ih.trans (List.prefix_append _ _)

/-- The complete run circuit has no forward references. -/
theorem circuitRunGates_ordered (machine : NTM 1) (positions : ℕ)
    (fixedInput : List Bool) (inputs steps : ℕ) :
    circuitGatesInOrder inputs (circuitRunGates machine positions fixedInput inputs steps) := by
  induction steps with
  | zero => exact circuitInitialGates_ordered machine positions fixedInput inputs
  | succ steps ih =>
      rw [circuitRunGates]
      apply circuitGatesInOrder_append ih
      rw [circuitRunGates_width]
      apply circuitStep_ordered machine positions false
      · simp only [circuitTrueWire, circuitRunWidth]
        omega
      · simp only [circuitFalseWire, circuitRunWidth]
        omega
      · intro signal hs
        exact circuitRunWire_lt machine positions inputs steps signal hs

end Permanents
