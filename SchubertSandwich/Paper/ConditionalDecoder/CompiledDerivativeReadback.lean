import SchubertSandwich.Paper.ConditionalDecoder.TargetMachineGraph
import SchubertSandwich.Paper.ConditionalDecoder.ChartTangentRunSpec
import SchubertSandwich.Paper.ConditionalDecoder.OrderedSweepPublished

/-! # The physical derivative packet exposes the exact original and direction-labelled gates -/

noncomputable section

namespace Sandwich

open Complexity Encodings TangentSweep

section

variable {ι κ : Type*} [DecidableEq ι] {count outputs : ℕ}
  (wires : LabelledWires ι κ) (literals : RationalProgramLiterals wires.program)
  (order : ι ≃ Fin count) (outputOrder : κ ≃ Fin outputs)

/-- Arithmetic and output streams of the same ordered derivative graph. -/
def typedChartGraph : List Bool :=
  let sweep := buildOrdered literals order wires.program.size le_rfl
  pair (sweep.code order) (pairSnd (chartWireTable wires outputOrder (fun j =>
    (order j).val) literals))

local notation "TS" => buildOrdered literals order wires.program.size le_rfl

/-- Compiling a physically encoded primal packet yields its typed ordered derivative sweep. -/
theorem chartPacketDifferential_from_primal (source : List Bool)
    (hfree : chartPacketFreeCount source = count)
    (hprimal : chartPacketPrimal source = chartWireTable wires outputOrder
      (fun j => (order j).val) literals)
    (hvalid : wires.program.Valid Set.univ 4) :
    chartPacketDifferential source = typedChartGraph wires literals order outputOrder := by
  rw [chartPacketDifferential_eq]
  rw [hfree, hprimal, show pairFst (chartWireTable wires outputOrder
    (fun j => (order j).val) literals) = chartProgramWord (fun j => (order j).val) literals from
      pairFst_pair _ _]
  rw [chartTangentRun_spec literals order hvalid]
  rfl

/-- The physically compiled gates are all and only the original gates and their forward
derivatives. -/
theorem typedChartGraph_gates :
    chartDifferentialGates (typedChartGraph wires literals order outputOrder) =
      chartProgramWord (fun j => (order j).val) (TS).literals := by
  simp only [chartDifferentialGates, typedChartGraph, WithLiterals.code, pairFst_pair]

/-- The numeric output reader publishes the same pointer as the corresponding typed wire. -/
theorem typedChartGraph_output (i : κ) (g : Fin wires.program.size) (h : wires.output i
    = Sum.inr g) :
    chartGateNumber (chartDifferentialGates (typedChartGraph wires literals order outputOrder))
      (chartDifferentialOutputPointer (typedChartGraph wires literals order outputOrder)
        (outputOrder i).val) =
      ((TS).sweep.original g).val := by
  have read := chartWireTable_read wires outputOrder (fun j => (order j).val) literals i
  rw [h] at read
  unfold chartDifferentialOutputPointer
  rw [typedChartGraph_gates]
  simp only [typedChartGraph, pairSnd_pair, read]
  have ptr : indexedChartWire (fun j => (order j).val) (Sum.inr g : ι ⊕ Fin wires.program.size) =
      indexedChartWire (fun j => (order j).val)
        (Sum.inr ((TS).sweep.original g) : ι ⊕ Fin (TS).sweep.program.size) := by
    change true :: g.val.bits = true :: ((TS).sweep.original g).val.bits
    rw [buildOrdered_original_val]
  rw [ptr]
  exact chartGateNumber_spec (fun j => (order j).val) (TS).literals ((TS).sweep.original g)

/-- The row decoder selects exactly the derivative of the reported output in the chosen
direction. -/
theorem typedChartGraph_derivative (i : κ) (g : Fin wires.program.size) (h : wires.output i
    = Sum.inr g)
    (j : ι) (out : Fin (TS).sweep.program.size) (hderiv : (TS).sweep.derivative g j = Sum.inr out) :
    chartGateNumber (chartDifferentialGates (typedChartGraph wires literals order outputOrder))
      (chartDifferentialRowPointer (typedChartGraph wires literals order outputOrder)
        (outputOrder i).val (order j).val) = out.val := by
  have read := chartWireTable_read wires outputOrder (fun j => (order j).val) literals i
  rw [h] at read
  have size := chartDerivativeRows_count order (TS).sweep.derivative
  unfold chartDifferentialRowPointer chartDifferentialOutputPointer
  rw [typedChartGraph_gates]
  simp only [typedChartGraph, WithLiterals.code, pairFst_pair, pairSnd_pair, read,
    indexedChartWire, List.drop_succ_cons, List.drop_zero, Nat.fromBitsLE_bits, size,
      min_eq_left g.isLt.le]
  have row := chartDerivativeRows_at order (TS).sweep.derivative g j
  rw [hderiv] at row
  rw [row]
  exact chartGateNumber_spec (fun j => (order j).val) (TS).literals out

end

end Sandwich
