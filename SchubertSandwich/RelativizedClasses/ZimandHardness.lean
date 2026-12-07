import SchubertSandwich.RelativizedClasses.Parity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold

/-! # Exponential-time hardness against oracle circuits

Oracle gates may take words of any length, with every input wire counted toward circuit size.
-/

namespace RelativizedClasses

open Complexity
open scoped BigOperators

/-- Deterministic time exponential in a linear function of the input length. -/
def E : Set Language := ⋃ c : ℕ, DTIME (fun n => 2 ^ (c * n))

/-- Polynomial-space completeness for polynomial-time many-one reductions. -/
def PSPACEComplete (oracle : Language) : Prop :=
  oracle ∈ PSPACE ∧ ∀ language ∈ PSPACE, ManyOneReduces language oracle

/-- A gate with access to the input and to the outputs of all earlier gates. -/
inductive OracleGate (inputCount earlier : ℕ)
  | input (index : Fin inputCount)
  | constant (value : Bool)
  | neg (source : Fin earlier)
  | conj (left right : Fin earlier)
  | disj (left right : Fin earlier)
  | query (inputs : List (Fin earlier))

private def OracleGate.queryWidth {inputCount earlier : ℕ} :
    OracleGate inputCount earlier → ℕ
  | .query inputs => inputs.length
  | _ => 0

/-- A topologically numbered Boolean circuit with unbounded fan-out and word oracle gates. -/
structure OracleCircuit (inputCount : ℕ) where
  /-- The number of gates, including constants and input gates. -/
  gateCount : ℕ
  /-- Every gate refers only to gates with smaller indices. -/
  gate : (i : Fin gateCount) → OracleGate inputCount i.val
  /-- The output gate. -/
  output : Fin gateCount

/-- Circuit size counts gates and the total number of wires entering oracle gates. -/
def OracleCircuit.size {n : ℕ} (circuit : OracleCircuit n) : ℕ :=
  circuit.gateCount + ∑ i, (circuit.gate i).queryWidth

/-- Evaluate one gate recursively in the gate order, passing ordered words to oracle gates. -/
noncomputable def OracleCircuit.evalGate {n : ℕ} (circuit : OracleCircuit n)
    (oracle : Language) (input : Fin n → Bool) (i : Fin circuit.gateCount) : Bool := by
  classical
  exact match circuit.gate i with
  | .input j => input j
  | .constant value => value
  | .neg j => !(circuit.evalGate oracle input ⟨j.val, j.isLt.trans i.isLt⟩)
  | .conj j k => circuit.evalGate oracle input ⟨j.val, j.isLt.trans i.isLt⟩ &&
      circuit.evalGate oracle input ⟨k.val, k.isLt.trans i.isLt⟩
  | .disj j k => circuit.evalGate oracle input ⟨j.val, j.isLt.trans i.isLt⟩ ||
      circuit.evalGate oracle input ⟨k.val, k.isLt.trans i.isLt⟩
  | .query wires => decide ((wires.map fun j =>
      circuit.evalGate oracle input ⟨j.val, j.isLt.trans i.isLt⟩) ∈ oracle)
termination_by i.val
decreasing_by all_goals exact Fin.isLt _

/-- Evaluate a circuit using the specified decision oracle. -/
noncomputable def OracleCircuit.eval {n : ℕ} (circuit : OracleCircuit n)
    (oracle : Language) (input : Fin n → Bool) : Bool :=
  circuit.evalGate oracle input circuit.output

/-- The circuit decides membership on words of exactly its input length. -/
def OracleCircuit.Computes {n : ℕ} (circuit : OracleCircuit n)
    (oracle language : Language) : Prop :=
  ∀ x : Fin n → Bool, circuit.eval oracle x = true ↔ List.ofFn x ∈ language

/-- Almost-everywhere exponential size hardness against circuits with membership gates
for a PSPACE-complete language.
The positive integer power corresponds to a lower-bound exponent given by its reciprocal. -/
def ZimandCircuit : Prop :=
  ∃ (hard spaceComplete : Language), hard ∈ E ∧ PSPACEComplete spaceComplete ∧
    ∃ power : ℕ, 0 < power ∧ ∃ cutoff : ℕ, ∀ n ≥ cutoff,
      ∀ circuit : OracleCircuit n,
        circuit.Computes spaceComplete hard → 2 ^ n ≤ circuit.size ^ power

end RelativizedClasses
