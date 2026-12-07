import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutRoundMachine
import SchubertSandwich.RelativizedClasses.NatOracleOptionalQuery
import SchubertSandwich.RelativizedClasses.CircuitIteration.OracleLoop

/-! # A reusable packed-state machine with one optional query per round -/

namespace RelativizedClasses.CircuitIteration

open Complexity Complexity.TM

/-- An FP query writer and FP continuations compiled to short register operations. -/
structure PackedOracleTransforms (query : List Bool → List Bool)
    (advance : Bool → List Bool → List Bool) where
  /-- A big-endian address, or the empty word to skip the query. -/
  request : RegisterTransform query
  /-- A new packed state produced from the original packed state and one reply. -/
  update : (reply : Bool) → RegisterTransform (advance reply)

namespace PackedOracleTransforms

variable {query : List Bool → List Bool} {advance : Bool → List Bool → List Bool}

/-- Six shared registers precede the three reusable callback scratch blocks. -/
def tapeCount (op : PackedOracleTransforms query advance) : ℕ :=
  6 + op.request.workCount + (op.update true).workCount + (op.update false).workCount

private abbrev register (op : PackedOracleTransforms query advance) (slot : Fin 6) :
    Fin op.tapeCount := ⟨slot.val, by have := slot.isLt; unfold tapeCount; omega⟩

/-- The current packed word. -/
abbrev stateTape (op : PackedOracleTransforms query advance) : Fin op.tapeCount :=
  op.register 0

/-- A unary cap used by the reset routines. -/
abbrev capacityTape (op : PackedOracleTransforms query advance) : Fin op.tapeCount :=
  op.register 1

/-- The callback output before rewinding and copying the query. -/
abbrev queryRawTape (op : PackedOracleTransforms query advance) : Fin op.tapeCount :=
  op.register 2

/-- The parked query register is read by the membership transition. -/
abbrev queryTape (op : PackedOracleTransforms query advance) : Fin op.tapeCount :=
  op.register 3

/-- The callback output before copying the packed successor. -/
abbrev nextRawTape (op : PackedOracleTransforms query advance) : Fin op.tapeCount :=
  op.register 4

/-- The successor register is preserved while the other data registers are cleared. -/
abbrev nextTape (op : PackedOracleTransforms query advance) : Fin op.tapeCount :=
  op.register 5

/-- The request transform reads the packed word and writes to its raw output register. -/
def requestSlots (op : PackedOracleTransforms query advance) :
    Fin (op.request.workCount + 2) ↪ Fin op.tapeCount :=
  registerSlots 6 (by unfold tapeCount; omega) op.stateTape op.queryRawTape
    (by intro eq; have := congrArg Fin.val eq; contradiction)
    (by change 0 < 6; decide) (by change 2 < 6; decide)

private abbrev updateOffset (op : PackedOracleTransforms query advance) (reply : Bool) : ℕ :=
  6 + op.request.workCount + if reply then 0 else (op.update true).workCount

/-- Each continuation's scratch is disjoint from the request writer's scratch. -/
def updateSlots (op : PackedOracleTransforms query advance) (reply : Bool) :
    Fin ((op.update reply).workCount + 2) ↪ Fin op.tapeCount :=
  registerSlots (op.updateOffset reply) (by cases reply <;> simp [updateOffset, tapeCount])
    op.stateTape op.nextRawTape (by intro eq; have := congrArg Fin.val eq; contradiction)
    (by unfold updateOffset; change 0 < _; omega)
    (by unfold updateOffset; change 4 < _; omega)

/-- The boundary between rounds has one packed word, a capacity, and reset scratch. -/
def boundary (op : PackedOracleTransforms query advance) (input word : List Bool) (cap : ℕ) :
    MachineTapes op.tapeCount :=
  ⟨registerWord input, fun i =>
    if i = op.stateTape then registerWord word
    else if i = op.capacityTape then regTape cap else parkedBlank, parkedBlank⟩

/-- Clear every auxiliary register except the successor word and capacity. -/
def cleanupTargets (op : PackedOracleTransforms query advance) : List (Fin op.tapeCount) :=
  (List.finRange op.tapeCount).filter fun i => i ≠ op.capacityTape ∧ i ≠ op.nextTape

/-- Restore the boundary after a successor has been computed. -/
def cleanup (op : PackedOracleTransforms query advance) : TM op.tapeCount :=
  seqTM (resetTapesTM op.cleanupTargets op.capacityTape)
    (seqTM (copyToVirtualInputTM op.nextTape op.stateTape)
      (resetTapesTM [op.nextTape] op.capacityTape))

/-- A response branch computes the updated word and restores the reusable registers. -/
noncomputable def continuation (op : PackedOracleTransforms query advance) (reply : Bool) :
    TM op.tapeCount :=
  seqTM (transformRegisterTM (op.update reply) (op.updateSlots reply) op.nextTape) op.cleanup

/-- Produce the address, make the optional membership transition, and compute the successor. -/
noncomputable def round (op : PackedOracleTransforms query advance) :
    NatOracleMachine op.tapeCount :=
  NatOracleMachine.optionalQuery (transformRegisterTM op.request op.requestSlots op.queryTape)
    (op.continuation true) (op.continuation false) op.queryTape

/-- Iterate the bounded round with a leading terminal flag in the packed word. -/
noncomputable def loop (op : PackedOracleTransforms query advance) : NatOracleMachine op.tapeCount
  :=
  parkedOracleLoop op.round op.stateTape

end PackedOracleTransforms

end RelativizedClasses.CircuitIteration
