import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.OracleSplice
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.ParallelUnroll
import Mathlib.Algebra.BigOperators.Fin

/-! # Gate and query-wire counts under layer unrolling and splicing -/

namespace RelativizedClasses

open Complexity
open scoped BigOperators

/-- Only a query contributes its input length to the extra wire cost. -/
def OracleGate.oracleWires {m k : ℕ} : OracleGate m k → ℕ
  | .query wires => wires.length
  | _ => 0

private theorem OracleGate.oracleWires_useEarlier {m n a b : ℕ}
    (port : Fin n → Fin b) (prior : Fin a → Fin b) (gate : OracleGate n a) :
    (gate.useEarlier (m := m) port prior).oracleWires = gate.oracleWires := by
  cases gate <;> simp [OracleGate.useEarlier, OracleGate.oracleWires]

/-- Separate gate count from the sum of all query arities. -/
theorem OracleCircuit.size_as_sum {n : ℕ} (C : OracleCircuit n) :
    C.size = C.gateCount + ∑ i, (C.gate i).oracleWires := rfl

/-- Feeding already computed outputs into another circuit adds their gate and query-wire costs. -/
theorem OracleCircuit.size_splice {m n : ℕ} (left : OracleCircuit m) (right : OracleCircuit n)
    (ports : Fin n → Fin left.gateCount) :
    (left.splice right ports).size = left.size + right.size := by
  simp only [OracleCircuit.size_as_sum]
  change left.gateCount + right.gateCount +
      ∑ i : Fin (left.gateCount + right.gateCount), ((left.splice right ports).gate i).oracleWires =
    _
  rw [Fin.sum_univ_add]
  have hleft : (∑ i : Fin left.gateCount,
        ((left.splice right ports).gate (Fin.castAdd right.gateCount i)).oracleWires) =
      ∑ i, (left.gate i).oracleWires := by
    apply Finset.sum_congr rfl
    intro i _
    change ((left.splice right ports).gate (left.leftPort right i)).oracleWires = _
    rw [OracleCircuit.splicedGate_left]
  have hright : (∑ i : Fin right.gateCount,
        ((left.splice right ports).gate (Fin.natAdd left.gateCount i)).oracleWires) =
      ∑ i, (right.gate i).oracleWires := by
    apply Finset.sum_congr rfl
    intro i _
    change ((left.splice right ports).gate (left.rightPort right i)).oracleWires = _
    rw [OracleCircuit.splicedGate_right, OracleGate.oracleWires_useEarlier]
  rw [hleft, hright]
  omega

private theorem ParallelBitGate.toOracleGate_oracleWires {m n k : ℕ}
    (wire : Fin n → Fin k) (g : ParallelBitGate n) :
    (g.toOracleGate (inputCount := m) wire).oracleWires = 0 := by
  cases g <;> rfl

/-- Unrolling costs exactly one gate per parallel wire and layer. -/
theorem ParallelBitCircuit.unroll_size (c : ParallelBitCircuit) (hw : 0 < c.width) :
    (c.unroll hw).size = (c.depth + 1) * c.width := by
  rw [OracleCircuit.size_as_sum]
  change (c.depth + 1) * c.width + ∑ i, (c.unrolledGate hw i).oracleWires = _
  have hzero (i : Fin ((c.depth + 1) * c.width)) : (c.unrolledGate hw i).oracleWires = 0 := by
    unfold ParallelBitCircuit.unrolledGate
    dsimp only
    split
    · split <;> rfl
    · exact ParallelBitGate.toOracleGate_oracleWires _ _
  simp only [hzero, Finset.sum_const_zero, Nat.add_zero]

end RelativizedClasses

