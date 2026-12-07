import SchubertSandwich.Permanents.CircuitCookLevinRunLayout

/-! # Direct addressing in the machine circuit

An offset in the initial segment selects an initial gate. A later offset
selects its step, target signal and formula-block gate.
-/

namespace Permanents

open Complexity Complexity.SAT

/-- Initial gates keep their addresses throughout the run. -/
theorem circuitRunGates_getInitial (machine : NTM 1) (positions : ℕ)
    (fixedInput : List Bool) (inputs steps index : ℕ)
    (hindex : index < circuitSignalCount machine positions + 2) :
    (circuitRunGates machine positions fixedInput inputs steps)[index]? =
      (circuitInitialGates machine positions fixedInput inputs)[index]? := by
  obtain ⟨tail, ht⟩ := circuitRunGates_prefix machine positions fixedInput inputs
    (Nat.zero_le steps)
  change circuitInitialGates machine positions fixedInput inputs ++ tail = _ at ht
  rw [← ht, List.getElem?_append_left]
  rwa [circuitInitialGates_length]

/-- One step gate has its address at the selected layer and formula-block offset. -/
theorem circuitRunGates_getStep (machine : NTM 1) (positions : ℕ)
    (fixedInput : List Bool) (inputs steps t : ℕ) (ht : t < steps)
    (signal : Fin (circuitSignalCount machine positions))
    (offset : ℕ) (hoffset : offset < circuitStepStride machine positions) :
    let earlier := circuitRunGates machine positions fixedInput inputs t
    let gates := circuitRunGates machine positions fixedInput inputs steps
    let width := circuitRunWidth machine positions inputs t +
      signal.val * circuitStepStride machine positions
    let one := circuitTrueWire inputs
    let zero := circuitFalseWire inputs
    let prev := fun s => circuitRunWire machine positions inputs s t
    gates[earlier.length + (signal.val * circuitStepStride machine positions + offset)]? =
      (circuitFormula width one zero
        (circuitStepTerms machine positions false one zero prev signal))[offset]? := by
  dsimp only
  let before := circuitRunGates machine positions fixedInput inputs t
  let after := circuitRunGates machine positions fixedInput inputs (t + 1)
  let stride := circuitStepStride machine positions
  let tailIndex := signal.val * stride + offset
  let gateIndex := before.length + tailIndex
  have hlt : tailIndex < circuitSignalCount machine positions * stride := by
    calc
      _ < signal.val * stride + stride := Nat.add_lt_add_left hoffset _
      _ = (signal.val + 1) * stride := (Nat.succ_mul _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ signal.isLt
  have hbound : gateIndex < after.length := by
    dsimp only [gateIndex, after]
    rw [circuitRunGates, List.length_append, circuitStep_length]
    exact Nat.add_lt_add_left hlt _
  obtain ⟨tail, htail⟩ := circuitRunGates_prefix machine positions fixedInput inputs
    (Nat.succ_le_of_lt ht)
  change after ++ tail = _ at htail
  change (circuitRunGates machine positions fixedInput inputs steps)[gateIndex]? = _
  rw [← htail, List.getElem?_append_left hbound]
  dsimp only [after]
  rw [circuitRunGates]
  have hle : before.length ≤ gateIndex := Nat.le_add_right _ _
  rw [List.getElem?_append_right hle]
  have hsub : gateIndex - before.length = tailIndex := Nat.add_sub_cancel_left _ _
  rw [hsub]
  exact circuitStep_get machine positions _ false _ _ _ signal offset hoffset

end Permanents
