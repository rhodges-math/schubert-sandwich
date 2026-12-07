import SchubertSandwich.Permanents.CircuitCookLevinRunLayout

/-! # Correct simulation through all verifier steps

The initialization gives the padded trace at time zero. Each later layer
keeps the shared constants and advances the represented configuration.
-/

namespace Permanents

open Complexity Complexity.SAT

private theorem circuitRunConstants_eval (machine : NTM 1) (positions steps : ℕ)
    (fixedInput witness : Assignment) :
    let trace := circuitTrace witness
      (circuitRunGates machine positions fixedInput witness.length steps)
    (circuitTrueWire witness.length).eval trace = true ∧
      (circuitFalseWire witness.length).eval trace = false := by
  let first := circuitInitialGates machine positions fixedInput witness.length
  obtain ⟨tail, ht⟩ := circuitRunGates_prefix machine positions
    fixedInput witness.length (Nat.zero_le steps)
  change first ++ tail = _ at ht
  rw [← ht]
  have hfirst : first.length = circuitSignalCount machine positions + 2 :=
    circuitInitialGates_length machine positions fixedInput witness.length
  have h := circuitInitialGates_constants machine positions fixedInput witness
  simp only [circuitTrueWire, circuitFalseWire, circuitPositive_eval]
  rw [circuitTrace_append_get witness first tail (by omega),
    circuitTrace_append_get witness first tail (by omega)]
  exact h

private theorem circuitTape_fcfg_lt (machine : NTM 1) (input : List Bool)
    {steps positions : ℕ} (hsteps : steps < positions) (tape : Fin 3) :
    (circuitTape (fcfg machine input (fun _ => false) steps) tape).head < positions := by
  obtain ⟨hi, hw, ho⟩ := trace_heads_le machine (fun _ => false) input steps
  fin_cases tape
  · exact hi.trans_lt hsteps
  · exact hw.trans_lt hsteps
  · exact ho.trans_lt hsteps

/-- The output wires at each layer agree with the padded machine trace. -/
theorem circuitRunGates_eval (machine : NTM 1) (positions : ℕ)
    (fixedInput witness : Assignment) (steps : ℕ) (hsteps : steps < positions)
    (s : CircuitSignal machine.Q) (hs : s.inWindow positions) :
    (circuitRunWire machine positions witness.length s steps).eval
        (circuitTrace witness (circuitRunGates machine positions fixedInput witness.length steps)) =
      s.eval (fcfg machine (fixedInput ++ witness) (fun _ => false) steps) := by
  let index : Fin (circuitSignalCount machine positions) :=
    ⟨circuitSignalIndex machine positions s, circuitSignalIndex_lt machine positions s hs⟩
  have hindex : circuitSignalOfIndex machine positions index = s :=
    circuitSignalOfIndex_index machine positions s hs
  induction steps generalizing s with
  | zero =>
      rw [circuitRunGates, circuitRunWire, circuitPositive_eval]
      have hi := circuitInitialGates_eval machine positions fixedInput witness index
      rw [hindex] at hi
      exact hi
  | succ steps ih =>
      let a :=
        circuitTrace witness (circuitRunGates machine positions fixedInput witness.length steps)
      let cfg := fcfg machine (fixedInput ++ witness) (fun _ => false) steps
      have hlen : a.length = circuitRunWidth machine positions witness.length steps := by
        rw [circuitTrace_length, circuitRunGates_width]
      have h1 : (circuitTrueWire witness.length).var < a.length := by
        simp only [hlen, circuitTrueWire, circuitRunWidth]
        omega
      have h0 : (circuitFalseWire witness.length).var < a.length := by
        simp only [hlen, circuitFalseWire, circuitRunWidth]
        omega
      obtain ⟨hv1, hv0⟩ := circuitRunConstants_eval machine positions steps fixedInput witness
      have hprev (signal : CircuitSignal machine.Q) (h : signal.inWindow positions) :
          (circuitRunWire machine positions witness.length signal steps).var < a.length := by
        rw [hlen]
        exact circuitRunWire_lt machine positions witness.length steps signal h
      have ht : steps < positions := by omega
      have hvalue := circuitStep_eval machine positions false a cfg h1 h0 hv1 hv0 hprev
        (fun signal h => ih ht signal h (circuitSignalOfIndex_index machine positions signal h))
        (circuitTape_fcfg_lt machine (fixedInput ++ witness) ht) index
      rw [hindex, hlen] at hvalue
      rw [circuitRunGates, circuitTrace_append, circuitRunWire, circuitPositive_eval, fcfg_succ]
      exact hvalue

end Permanents
