import SchubertSandwich.Permanents.CircuitCookLevinGates
import SchubertSandwich.Permanents.CircuitCookLevinRead

/-! # Arithmetic fields for the initial gates

A binary symbol at a witness position reads a free input. The other
initial values are constants determined by the fixed data.
-/

namespace Permanents

open Complexity.SAT

/-- Whether the initial signal is read from a witness variable. -/
def circuitInitialReadsBit (fixedInput : Assignment) (inputs : ℕ)
    (fields : CircuitSignalFields) : Prop :=
  fields.kind = 2 ∧ fields.tape = 0 ∧ 0 < fields.position ∧
    fixedInput.length ≤ fields.position - 1 ∧
    fields.position - 1 - fixedInput.length < inputs ∧ fields.symbol < 2

/-- The initial gate's choice of a constant or an input variable is decidable. -/
instance circuitInitialReadsBitDecidable (fixedInput : Assignment) (inputs : ℕ)
    (fields : CircuitSignalFields) :
    Decidable (circuitInitialReadsBit fixedInput inputs fields) := by
  unfold circuitInitialReadsBit
  infer_instance

/-- The Boolean value of a fixed initial signal. -/
def circuitInitialValue (start : ℕ) (fixedInput : Assignment) (inputs : ℕ)
    (fields : CircuitSignalFields) : Bool :=
  if fields.kind = 0 then decide (start = fields.position)
  else if fields.kind = 1 then decide (0 = fields.position)
  else if fields.position = 0 then decide (3 = fields.symbol)
  else if fields.tape ≠ 0 then decide (2 = fields.symbol)
  else if fields.position - 1 < fixedInput.length then
    decide ((if fixedInput.get (fields.position - 1) then 1 else 0) = fields.symbol)
  else if fields.position - 1 - fixedInput.length < inputs then false
  else decide (2 = fields.symbol)

/-- The witness literal used at a binary input-cell signal. -/
def circuitInitialBitWire (fixedInput : Assignment) (fields : CircuitSignalFields) : Lit :=
  ⟨decide (fields.symbol = 1), fields.position - 1 - fixedInput.length⟩

/-- The numerical description of one initial gate. -/
def circuitInitialFieldsGate (start : ℕ) (fixedInput : Assignment) (inputs : ℕ)
    (fields : CircuitSignalFields) : CircuitGate :=
  if circuitInitialReadsBit fixedInput inputs fields then
    .or (circuitInitialBitWire fixedInput fields) (circuitInitialBitWire fixedInput fields)
  else .constant (circuitInitialValue start fixedInput inputs fields)

end Permanents
