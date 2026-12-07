import SchubertSandwich.Permanents.CircuitCookLevinStepCode
import SchubertSandwich.Permanents.CircuitCookLevinVerifier
import SchubertSandwich.Permanents.CircuitCookLevinInitialFP

/-! # Arithmetic access to the full verifier circuit

The gate's index tells whether to read the initial layer, one tape step,
or the final verdict. Each step uses the same signal and formula layout.
-/

namespace Permanents

open Complexity Complexity.SAT Tableau

/-- The layer, signal and local offset of a machine-step gate. -/
structure CircuitStepAddress where
  /-- The number of earlier transition layers. -/
  step : ℕ
  /-- The signal block in this transition. -/
  signal : ℕ
  /-- The gate's offset in its signal block. -/
  offset : ℕ

/-- Decode an absolute gate index past the initial segment. -/
def circuitStepAddress (machine : NTM 1) (positions index : ℕ) : CircuitStepAddress :=
  let signals := circuitSignalCount machine positions
  let stride := circuitStepStride machine positions
  let layer := signals * stride
  let afterInit := index - (signals + 2)
  let withinLayer := afterInit % layer
  ⟨afterInit / layer, withinLayer / stride, withinLayer % stride⟩

/-- A decoded step address is in range and recomposes to the original index. -/
theorem circuitStepAddress_spec (machine : NTM 1) (positions steps index : ℕ)
    (hinit : circuitSignalCount machine positions + 2 ≤ index)
    (hin : index < circuitSignalCount machine positions + 2 +
      steps * (circuitSignalCount machine positions * circuitStepStride machine positions)) :
    let address := circuitStepAddress machine positions index
    address.step < steps ∧ address.signal < circuitSignalCount machine positions ∧
      address.offset < circuitStepStride machine positions ∧
      circuitSignalCount machine positions + 2 +
        address.step *
          (circuitSignalCount machine positions * circuitStepStride machine positions) +
        (address.signal * circuitStepStride machine positions + address.offset) = index := by
  let signals := circuitSignalCount machine positions
  let stride := circuitStepStride machine positions
  let layer := signals * stride
  let afterInit := index - (signals + 2)
  let withinLayer := afterInit % layer
  have hr : afterInit < steps * layer := by dsimp only [afterInit, layer, signals, stride]; omega
  have hstride : 0 < stride := by dsimp only [stride, circuitStepStride]; exact Nat.succ_pos _
  have hl : 0 < layer := by
    by_contra hh
    have hz : layer = 0 := Nat.eq_zero_of_not_pos hh
    rw [hz, Nat.mul_zero] at hr
    exact Nat.not_lt_zero _ hr
  have hp : withinLayer < signals * stride := Nat.mod_lt afterInit hl
  refine ⟨(Nat.div_lt_iff_lt_mul hl).mpr hr, (Nat.div_lt_iff_lt_mul hstride).mpr hp,
    Nat.mod_lt _ hstride, ?_⟩
  change signals + 2 + afterInit / layer * layer +
    (withinLayer / stride * stride + withinLayer % stride) = index
  rw [Nat.div_add_mod' withinLayer stride, Nat.add_assoc, Nat.div_add_mod' afterInit layer]
  dsimp only [afterInit]
  omega

/-- Read the denoted gate using only arithmetic, fixed input bits and the transition table. -/
noncomputable def circuitVerifierGateAt (machine : NTM 1) (fixedInput : Assignment)
    (inputs steps index : ℕ) : CircuitGate :=
  let positions := steps + 2
  let initial := circuitSignalCount machine positions + 2
  let run := initial + steps *
    (circuitSignalCount machine positions * circuitStepStride machine positions)
  if index < initial then
    circuitInitialGateAt (Fintype.card machine.Q) (stateIdx machine machine.qstart)
      positions fixedInput inputs index
  else if index < run then
    let address := circuitStepAddress machine positions index
    .or (circuitStepGateLeft machine positions inputs address.step address.signal address.offset)
      (circuitStepGateRight machine positions inputs address.step address.signal address.offset)
  else if index = run then circuitVerdictGate machine positions inputs steps
  else .constant false

/-- The arithmetic gate program agrees with the verifier circuit. -/
theorem circuitVerifierGateAt_eq (machine : NTM 1) (fixedInput : Assignment)
    (inputs steps index : ℕ) :
    circuitGateAt (verifierCircuit machine fixedInput inputs steps).gates index =
      circuitVerifierGateAt machine fixedInput inputs steps index := by
  let positions := steps + 2
  let first := circuitSignalCount machine positions + 2
  let run := first + steps *
    (circuitSignalCount machine positions * circuitStepStride machine positions)
  let gates := circuitRunGates machine positions fixedInput inputs steps
  let last := circuitVerdictGate machine positions inputs steps
  have hlen : gates.length = run := circuitRunGates_length _ _ _ _ _
  change ((gates ++ [last])[index]?).getD (.constant false) = _
  by_cases hfirst : index < first
  · have hb : index < gates.length := by
      rw [hlen]
      exact hfirst.trans_le (Nat.le_add_right _ _)
    rw [List.getElem?_append_left hb, circuitRunGates_getInitial machine positions
      fixedInput inputs steps index hfirst, circuitInitialGates_get machine positions
      fixedInput inputs index hfirst]
    dsimp only [first, positions] at hfirst
    simp only [Option.getD_some, circuitVerifierGateAt, ite_eq_left hfirst]
    rfl
  · by_cases hrun : index < run
    · have hb : index < gates.length := by rwa [hlen]
      let address := circuitStepAddress machine positions index
      obtain ⟨htime, hsign, hoff, haddr⟩ :=
        circuitStepAddress_spec machine positions steps index (Nat.le_of_not_gt hfirst) hrun
      let sign : Fin (circuitSignalCount machine positions) := ⟨address.signal, hsign⟩
      have h := circuitRunGates_getStepCode machine positions (by dsimp only [positions]; omega)
        fixedInput inputs steps address.step htime sign address.offset hoff
      dsimp only at h
      have hi : (circuitRunGates machine positions fixedInput inputs address.step).length +
          (address.signal * circuitStepStride machine positions + address.offset) = index := by
        rw [circuitRunGates_length]
        exact haddr
      change gates[_]? = _ at h
      rw [hi] at h
      rw [List.getElem?_append_left hb, h]
      dsimp only [first, run, positions] at hfirst hrun
      simp only [Option.getD_some, circuitVerifierGateAt, ite_eq_right hfirst, ite_eq_left hrun]
      rfl
    · by_cases hend : index = run
      · have hb : gates.length ≤ index := by rw [hlen, hend]
        have hdiff : index - gates.length = 0 := by rw [hlen, hend, Nat.sub_self]
        rw [List.getElem?_append_right hb, hdiff, List.getElem?_cons_zero]
        dsimp only [first, run, positions] at hfirst hrun hend
        simp only [Option.getD_some, circuitVerifierGateAt, ite_eq_right hfirst, ite_eq_right hrun,
          ite_eq_left hend]
        rfl
      · have hb : (gates ++ [last]).length ≤ index := by
          rw [List.length_append, hlen, List.length_singleton]
          omega
        rw [List.getElem?_eq_none hb]
        dsimp only [first, run, positions] at hfirst hrun hend
        simp only [Option.getD_none, circuitVerifierGateAt, ite_eq_right hfirst, ite_eq_right hrun,
          ite_eq_right hend]

end Permanents
