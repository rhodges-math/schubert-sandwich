import SchubertSandwich.Permanents.CircuitCookLevinInstruction

/-! # Updating one-hot configuration signals

A fixed read tuple determines the new state and head positions. A cell is
either written with a specified symbol or retains its earlier signal.
-/

namespace Permanents

open Complexity Complexity.SAT Tableau

private def CircuitRead.instruction {width : ℕ} (machine : NTM 1)
    (r : CircuitRead machine.Q width) (choice : Bool) :=
  machine.δ choice r.state (r.symbol 0) (fun _ => r.symbol 1) (r.symbol 2)

private def CircuitRead.nextState {width : ℕ} (machine : NTM 1)
    (r : CircuitRead machine.Q width) (choice : Bool) : machine.Q :=
  if r.state = machine.qhalt then r.state else (r.instruction machine choice).1

private def CircuitRead.nextHead {width : ℕ} (machine : NTM 1)
    (r : CircuitRead machine.Q width) (choice : Bool) (tape : Fin 3) : ℕ :=
  let instruction := r.instruction machine choice
  if r.state = machine.qhalt then (r.position tape).val
  else
    let dir := if tape = 0 then instruction.2.2.2.1
      else if tape = 1 then instruction.2.2.2.2.1 0 else instruction.2.2.2.2.2
    Tableau.posMove (r.position tape).val dir

private def CircuitRead.writtenSymbol {width : ℕ} (machine : NTM 1)
    (r : CircuitRead machine.Q width) (choice : Bool) (tape : Fin 3)
    (position : ℕ) : Option Γ :=
  let instruction := r.instruction machine choice
  if r.state = machine.qhalt ∨ tape = 0 ∨ position = 0 ∨ position ≠ (r.position tape).val
  then none
  else if tape = 1 then some (instruction.2.1 0).toΓ else some instruction.2.2.1.toΓ

/-- A signal fixed by this read tuple, or the instruction to retain the preceding cell signal. -/
def CircuitRead.fixedSignal {width : ℕ} (machine : NTM 1)
    (r : CircuitRead machine.Q width) (choice : Bool) : CircuitSignal machine.Q → Option Bool
  | .state q => some (decide (r.nextState machine choice = q))
  | .head tape position => some (decide (r.nextHead machine choice tape = position))
  | .cell tape position symbol =>
      (r.writtenSymbol machine choice tape position).map fun written => decide (written = symbol)

private theorem ofCfg_nextState {width : ℕ} (machine : NTM 1)
    (cfg : Cfg 1 machine.Q) (within : ∀ tape, (circuitTape cfg tape).head < width)
    (choice : Bool) :
    (CircuitRead.ofCfg cfg within).nextState machine choice =
      (traceStep machine cfg choice).state := by
  rw [traceStep_state]
  simp [CircuitRead.nextState, CircuitRead.instruction, CircuitRead.ofCfg, circuitTape]

private theorem ofCfg_nextHead {width : ℕ} (machine : NTM 1)
    (cfg : Cfg 1 machine.Q) (within : ∀ tape, (circuitTape cfg tape).head < width)
    (choice : Bool) (tape : Fin 3) :
    (CircuitRead.ofCfg cfg within).nextHead machine choice tape =
      (circuitTape (traceStep machine cfg choice) tape).head := by
  fin_cases tape
  · simpa [CircuitRead.nextHead, CircuitRead.instruction, CircuitRead.ofCfg, circuitTape] using
      (traceStep_input_head machine cfg choice).symm
  · simpa [CircuitRead.nextHead, CircuitRead.instruction, CircuitRead.ofCfg, circuitTape] using
      (traceStep_work_head machine cfg choice).symm
  · simpa [CircuitRead.nextHead, CircuitRead.instruction, CircuitRead.ofCfg, circuitTape] using
      (traceStep_output_head machine cfg choice).symm

private theorem ofCfg_writtenSymbol {width : ℕ} (machine : NTM 1)
    (cfg : Cfg 1 machine.Q) (within : ∀ tape, (circuitTape cfg tape).head < width)
    (choice : Bool) (tape : Fin 3) (position : ℕ) :
    ((CircuitRead.ofCfg cfg within).writtenSymbol machine choice tape position).getD
        ((circuitTape cfg tape).cells position) =
      (circuitTape (traceStep machine cfg choice) tape).cells position := by
  fin_cases tape
  · simpa [CircuitRead.writtenSymbol, circuitTape] using
      (traceStep_input_cells machine cfg choice position).symm
  · change ((CircuitRead.ofCfg cfg within).writtenSymbol machine choice 1 position).getD
        ((cfg.work 0).cells position) = ((traceStep machine cfg choice).work 0).cells position
    by_cases hat : position = (cfg.work 0).head
    · subst position
      rw [traceStep_work_cells_self]
      by_cases halted : cfg.state = machine.qhalt
      · simp [CircuitRead.writtenSymbol, CircuitRead.ofCfg, circuitTape, Tape.read, halted]
      · by_cases hzero : (cfg.work 0).head = 0
        · simp [CircuitRead.writtenSymbol, CircuitRead.ofCfg, circuitTape, Tape.read, halted, hzero]
        · simp [CircuitRead.writtenSymbol, CircuitRead.instruction, CircuitRead.ofCfg,
            circuitTape, halted, hzero]
    · rw [traceStep_work_cells_ne machine cfg choice hat]
      simp [CircuitRead.writtenSymbol, CircuitRead.ofCfg, circuitTape, hat]
  · change ((CircuitRead.ofCfg cfg within).writtenSymbol machine choice 2 position).getD
        (cfg.output.cells position) = (traceStep machine cfg choice).output.cells position
    by_cases hat : position = cfg.output.head
    · subst position
      rw [traceStep_output_cells_self]
      by_cases halted : cfg.state = machine.qhalt
      · simp [CircuitRead.writtenSymbol, CircuitRead.ofCfg, circuitTape, Tape.read, halted]
      · by_cases hzero : cfg.output.head = 0
        · simp [CircuitRead.writtenSymbol, CircuitRead.ofCfg, circuitTape, Tape.read, halted, hzero]
        · simp [CircuitRead.writtenSymbol, CircuitRead.instruction, CircuitRead.ofCfg,
            circuitTape, halted, hzero]
    · rw [traceStep_output_cells_ne machine cfg choice hat]
      simp [CircuitRead.writtenSymbol, CircuitRead.ofCfg, circuitTape, hat]

/-- The selected instruction gives precisely the signals of the next bounded-machine step. -/
theorem CircuitRead.fixedSignal_ofCfg {width : ℕ} (machine : NTM 1)
    (cfg : Cfg 1 machine.Q) (within : ∀ tape, (circuitTape cfg tape).head < width)
    (choice : Bool) (signal : CircuitSignal machine.Q) :
    ((CircuitRead.ofCfg cfg within).fixedSignal machine choice signal).getD
        (signal.eval cfg) = signal.eval (traceStep machine cfg choice) := by
  cases signal with
  | state q =>
      rw [CircuitRead.fixedSignal, Option.getD_some, ofCfg_nextState]
      rfl
  | head tape position =>
      rw [CircuitRead.fixedSignal, Option.getD_some, ofCfg_nextHead]
      rfl
  | cell tape position symbol =>
      have h := ofCfg_writtenSymbol machine cfg within choice tape position
      rw [CircuitRead.fixedSignal]
      cases hw : (CircuitRead.ofCfg cfg within).writtenSymbol machine choice tape position
      · simp only [hw, Option.getD_none] at h
        simp only [Option.map_none, Option.getD_none, CircuitSignal.eval, h]
      · simp only [hw, Option.getD_some] at h
        simp only [Option.map_some, Option.getD_some, CircuitSignal.eval, h]

/-- The numerical transition fields agree with the term's optional bit. -/
theorem CircuitRead.fixedSignal_fields {width : ℕ} (machine : NTM 1)
    (r : CircuitRead machine.Q width) (signal : CircuitSignal machine.Q) :
    r.fixedSignal machine false signal =
      circuitFixedSignal (stateIdx machine r.state) (stateIdx machine machine.qhalt)
        (fun tape => (r.position tape).val)
        (circuitInstruction machine r.state (r.symbol 0) (r.symbol 1) (r.symbol 2))
        (signal.fields machine) := by
  have hstate (q q' : machine.Q) : stateIdx machine q = stateIdx machine q' ↔ q = q' :=
    (stateIdx_inj machine).eq_iff
  cases signal with
  | state q =>
      by_cases hhalt : r.state = machine.qhalt <;>
        simp [CircuitRead.fixedSignal, CircuitRead.nextState, CircuitRead.instruction,
          circuitFixedSignal, circuitSignalValue, circuitPreservesCell, CircuitSignal.fields,
          circuitInstruction, hstate, hhalt]
  | head tape position =>
      fin_cases tape <;>
        simp [CircuitRead.fixedSignal, CircuitRead.nextHead, CircuitRead.instruction,
          circuitFixedSignal, circuitSignalValue, circuitPreservesCell, CircuitSignal.fields,
          circuitTapeAt, circuitInstruction, circuitMoveAt_direction, hstate]
  | cell tape position symbol =>
      fin_cases tape <;>
        simp [CircuitRead.fixedSignal, CircuitRead.writtenSymbol, CircuitRead.instruction,
          circuitFixedSignal, circuitSignalValue, circuitPreservesCell, CircuitSignal.fields,
          circuitTapeAt, circuitInstruction, hstate, symIdx_inj.eq_iff] <;>
        split_ifs <;> simp_all

end Permanents
