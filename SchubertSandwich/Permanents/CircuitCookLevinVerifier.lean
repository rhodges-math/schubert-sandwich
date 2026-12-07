import SchubertSandwich.Permanents.CircuitCookLevinRun
import SchubertSandwich.Permanents.CountingCookLevinParameters
import SchubertSandwich.RelativizedClasses.Counting

/-! # A Boolean circuit for a bounded verifier

The halted-state signal and the verdict-cell signal determine the final
gate. Only the witness bits are free inputs.
-/

namespace Permanents

open Complexity Complexity.SAT RelativizedClasses

/-- The final OR of the negated halt and verdict signals. Its negative wire accepts. -/
noncomputable def circuitVerdictGate (machine : NTM 1)
    (positions inputs steps : ℕ) : CircuitGate :=
  let halted := circuitRunWire machine positions inputs (.state machine.qhalt) steps
  let yes := circuitRunWire machine positions inputs (.cell 2 1 Γ.one) steps
  .or (circuitComplement halted) (circuitComplement yes)

private theorem circuitVerdictGate_ordered (machine : NTM 1) (inputs steps : ℕ) :
    (circuitVerdictGate machine (steps + 2) inputs steps).inputsLt
      (circuitRunWidth machine (steps + 2) inputs steps) := by
  have hcell : (CircuitSignal.cell (Q := machine.Q) 2 1 Γ.one).inWindow (steps + 2) := by
    change 1 < steps + 2
    omega
  exact ⟨circuitRunWire_lt machine (steps + 2) inputs steps _ trivial,
    circuitRunWire_lt machine (steps + 2) inputs steps _ hcell⟩

/-- Unroll the verifier for the specified clock and negate its last gate output. -/
noncomputable def verifierCircuit (machine : NTM 1)
    (fixedInput : List Bool) (inputs steps : ℕ) : BooleanCircuit where
  inputs := inputs
  gates := circuitRunGates machine (steps + 2) fixedInput inputs steps ++
    [circuitVerdictGate machine (steps + 2) inputs steps]
  output := circuitComplement ⟨true, circuitRunWidth machine (steps + 2) inputs steps⟩
  ordered := by
    apply circuitGatesInOrder_append (circuitRunGates_ordered _ _ _ _ _)
    rw [circuitRunGates_width]
    exact ⟨circuitVerdictGate_ordered machine inputs steps, trivial⟩
  output_lt := by
    simp only [circuitComplement, List.length_append, List.length_singleton,
      ← Nat.add_assoc, circuitRunGates_width]
    exact Nat.lt_succ_self _

/-- The bounded circuit accepts precisely when the padded trace has a yes verdict. -/
theorem verifierCircuit_eval (machine : NTM 1)
    (fixedInput witness : Assignment) (steps : ℕ) :
    (verifierCircuit machine fixedInput witness.length steps).eval witness =
      let cfg := fcfg machine (fixedInput ++ witness) (fun _ => false) steps
      decide (cfg.state = machine.qhalt) && decide (cfg.output.cells 1 = Γ.one) := by
  let positions := steps + 2
  let gates := circuitRunGates machine positions fixedInput witness.length steps
  have hwidth : circuitRunWidth machine positions witness.length steps =
      witness.length + gates.length := (circuitRunGates_width _ _ _ _ _).symm
  change (circuitComplement ⟨true, circuitRunWidth machine positions witness.length steps⟩).eval
      (circuitTrace witness (gates ++ [circuitVerdictGate machine positions witness.length steps]))
    = _
  rw [circuitComplement_eval, circuitPositive_eval, hwidth, circuitTrace_snoc_get]
  simp only [circuitVerdictGate, CircuitGate.eval, circuitComplement_eval, Bool.not_or,
    Bool.not_not]
  have hh := circuitRunGates_eval machine positions fixedInput witness steps (by omega)
    (.state machine.qhalt) trivial
  have hy := circuitRunGates_eval machine positions fixedInput witness steps (by omega)
    (.cell 2 1 Γ.one) (by change 1 < steps + 2; omega)
  rw [hh, hy]
  rfl

/-- Compile a verifier for a fixed input and a prescribed witness width. -/
noncomputable def verifierCircuitFor (machine : TM 1) (budget : Polynomial ℕ)
    (input : List Bool) (width : ℕ) : BooleanCircuit :=
  verifierCircuit machine.toNTM (delimit input) width (cookLevinSteps budget (delimit input) width)

/-- An input to the verifier circuit is accepted exactly when it is an accepted witness. -/
theorem verifierCircuitFor_eval_iff (machine : TM 1) (budget : Polynomial ℕ)
    {verifier : Language} (hdecides : machine.DecidesInTime verifier budget.eval)
    (input : List Bool) (width : ℕ) (witness : Assignment) (hlen : witness.length = width) :
    (verifierCircuitFor machine budget input width).eval witness = true ↔
      pair input witness ∈ verifier := by
  subst width
  rw [verifierCircuitFor, verifierCircuit_eval]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  simpa only [pair, cookLevinSteps, List.length_append, List.length_replicate] using
    verifier_trace_accepts_iff machine budget hdecides (pair input witness)

/-- The accepting witnesses extend uniquely to satisfying assignments of the circuit formula. -/
noncomputable def verifierCircuitForSatisfyingEquiv (machine : TM 1) (budget : Polynomial ℕ)
    {verifier : Language} (hdecides : machine.DecidesInTime verifier budget.eval)
    (input : List Bool) (width : ℕ) :
    let circuit := verifierCircuitFor machine budget input width
    FiniteSatisfyingAssignment circuit.width circuit.cnf ≃
      {bits : Fin width → Bool // pair input (List.ofFn bits) ∈ verifier} :=
  (verifierCircuitFor machine budget input width).satisfyingEquiv.trans
    (Equiv.subtypeEquivRight fun _ =>
      verifierCircuitFor_eval_iff machine budget hdecides input width _ List.length_ofFn)

end Permanents
