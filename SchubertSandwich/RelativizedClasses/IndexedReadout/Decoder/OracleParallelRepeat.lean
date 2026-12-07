import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.OracleCircuitMass

/-! # Share the produced bits when composing or repeating parallel circuits -/

namespace RelativizedClasses

open Complexity Function

/-- An ordinary or oracle gate list with a distinguished wire for each output coordinate. -/
structure OraclePorts (inputCount outputCount : ℕ) where
  /-- The shared gate list. -/
  circuit : OracleCircuit inputCount
  /-- The port for each produced bit. -/
  output : Fin outputCount → Fin circuit.gateCount

/-- Reading the ports computes the produced bit vector. -/
noncomputable def OraclePorts.value {m n : ℕ} (ports : OraclePorts m n)
    (Q : Language) (input : Fin m → Bool) : Fin n → Bool :=
  fun j => ports.circuit.evalGate Q input (ports.output j)

/-- Insert one unrolling, using the earlier completed row as the next input. -/
def OraclePorts.parallelStep {m : ℕ} (c : ParallelBitCircuit) (hw : 0 < c.width)
    (ports : OraclePorts m c.literalCount) : OraclePorts m c.resultCount :=
  let next := c.unroll hw
  ⟨ports.circuit.splice next ports.output,
    fun j => ports.circuit.rightPort next (c.unrollPort (Fin.castLE c.resultCount_le j) le_rfl)⟩

/-- The last layer depends on exactly the one earlier produced row. -/
theorem OraclePorts.parallelStep_value {m : ℕ} (c : ParallelBitCircuit) (hw : 0 < c.width)
    (ports : OraclePorts m c.literalCount) (Q : Language) (input : Fin m → Bool) :
    (ports.parallelStep c hw).value Q input = c.eval (ports.value Q input) := by
  funext i
  change (ports.circuit.splice (c.unroll hw) ports.output).evalGate Q input
      (ports.circuit.rightPort (c.unroll hw) _) = c.layer _ c.depth _
  rw [OracleCircuit.evalGate_splice_right, c.evalGate_unroll]
  rfl

/-- One step adds just one unrolling's size. -/
theorem OraclePorts.parallelStep_size {m : ℕ} (c : ParallelBitCircuit) (hw : 0 < c.width)
    (ports : OraclePorts m c.literalCount) :
    (ports.parallelStep c hw).circuit.size = ports.circuit.size + (c.depth + 1) * c.width := by
  change (ports.circuit.splice (c.unroll hw) ports.output).size = _
  rw [OracleCircuit.size_splice, c.unroll_size]

/-- Repeated execution requires matching input and output row widths. -/
def OraclePorts.parallelRepeat {m : ℕ} (c : ParallelBitCircuit) (hw : 0 < c.width)
    (hcount : c.resultCount = c.literalCount) (ports : OraclePorts m c.literalCount) :
    ℕ → OraclePorts m c.literalCount
  | 0 => ports
  | time + 1 =>
    let next := (parallelRepeat c hw hcount ports time).parallelStep c hw
    ⟨next.circuit, next.output ∘ Fin.cast hcount.symm⟩

/-- The new row is the specified iterate of the simultaneous parallel update. -/
theorem OraclePorts.parallelRepeat_value {m : ℕ} (c : ParallelBitCircuit) (hw : 0 < c.width)
    (hcount : c.resultCount = c.literalCount) (ports : OraclePorts m c.literalCount)
    (Q : Language) (input : Fin m → Bool) (time : ℕ) :
    (ports.parallelRepeat c hw hcount time).value Q input =
      (fun row j => c.eval row (Fin.cast hcount.symm j))^[time] (ports.value Q input) := by
  induction time with
  | zero => rfl
  | succ time ih =>
    rw [Function.iterate_succ_apply']
    funext i
    change (((ports.parallelRepeat c hw hcount time).parallelStep c hw).value Q input)
      (Fin.cast hcount.symm i) = _
    rw [OraclePorts.parallelStep_value, ih]

/-- Repeating a parallel step shares every earlier gate list exactly once. -/
theorem OraclePorts.parallelRepeat_size {m : ℕ} (c : ParallelBitCircuit) (hw : 0 < c.width)
    (hcount : c.resultCount = c.literalCount) (ports : OraclePorts m c.literalCount) (time : ℕ) :
    (ports.parallelRepeat c hw hcount time).circuit.size =
      ports.circuit.size + time * ((c.depth + 1) * c.width) := by
  induction time with
  | zero => simp [OraclePorts.parallelRepeat]
  | succ time ih =>
    change ((ports.parallelRepeat c hw hcount time).parallelStep c hw).circuit.size = _
    rw [OraclePorts.parallelStep_size, ih, Nat.succ_mul time ((c.depth + 1) * c.width),
      Nat.add_assoc]

end RelativizedClasses

