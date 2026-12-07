import SchubertSandwich.Paper.ConditionalDecoder.ChartPacketDifferential
import SchubertSandwich.Paper.ConditionalDecoder.ChartProgramReads
import SchubertSandwich.Paper.ConditionalDecoder.TargetPhysicalPrefix
import SchubertSandwich.Paper.ConditionalDecoder.TargetMachineLookup
import SchubertSandwich.Paper.ConditionalDecoder.ChartPhysicalInputs
import SchubertSandwich.Paper.ConditionalDecoder.SlabShapeWords
import SchubertSandwich.Paper.ConditionalDecoder.SlabShiftWords
import SchubertSandwich.Paper.ConditionalDecoder.QEShapeStrideWords
import SchubertSandwich.Paper.ConditionalDecoder.SlabStaticBranchFP

/-! # Derive the complete chart arithmetic and indexed wires from the fixed packet -/

noncomputable section

namespace Sandwich

open Complexity Encodings PolynomialSystems

attribute [local irreducible] chartPacketDifferential targetMachineChartSource

/-- Reconstruct the polynomial-size chart and its tangent rows from the paper's original advice. -/
def targetMachineGraph (x : List Bool) : List Bool :=
  chartPacketDifferential (targetMachineChartSource x)

/-- Even for an exponentially long truth table, the decoded chart graph is polynomial in the
request. -/
theorem targetMachineGraph_mem_FP : targetMachineGraph ∈ FP :=
  mem_FP_comp targetMachineChartSource_mem_FP chartPacketDifferential_mem_FP

/-- The physical indexed solver reads the same arithmetic descriptors everywhere in a chart. -/
def targetMachineGateTable (x : List Bool) : List Bool := chartDifferentialGates
    (targetMachineGraph x)

/-- Each gate table is a polynomial-time field of the compiled chart. -/
theorem targetMachineGateTable_mem_FP : targetMachineGateTable ∈ FP := by
  have first : pairFst ∘ targetMachineGraph ∈ FP :=
    mem_FP_comp (f := targetMachineGraph) (g := pairFst) targetMachineGraph_mem_FP pairFst_mem_FP
  have second : pairFst ∘ (pairFst ∘ targetMachineGraph) ∈ FP :=
    mem_FP_comp (f := pairFst ∘ targetMachineGraph) (g := pairFst) first pairFst_mem_FP
  change pairFst ∘ pairFst ∘ targetMachineGraph ∈ FP
  exact second

/-- Bounded target-output pointers provide the published gate numbers used by the slab. -/
def targetMachineOutputGate (x : List Bool) (i : ℕ) : ℕ :=
  chartGateNumber (targetMachineGateTable x) (chartDifferentialOutputPointer
    (targetMachineGraph x) i)

/-- All output gate values used as addresses are saturated by the generated table size. -/
theorem targetMachineOutputGate_unary {X : List Bool → List Bool} {I : List Bool → ℕ}
    (hx : X ∈ FP) (hi : UnaryFn I) :
    UnaryFn (fun x => targetMachineOutputGate (X x) (I x)) := by
  have graph : (targetMachineGraph ∘ X) ∈ FP :=
    mem_FP_comp (f := X) (g := targetMachineGraph) hx targetMachineGraph_mem_FP
  have gates : (targetMachineGateTable ∘ X) ∈ FP :=
    mem_FP_comp (f := X) (g := targetMachineGateTable) hx targetMachineGateTable_mem_FP
  simpa only [targetMachineOutputGate, Function.comp_apply] using
    chartGateNumber_unary gates (chartDifferentialOutputPointer_mem_FP graph hi)

/-- The derivative addresses are selected from the tangent row at the published output. -/
def targetMachineDerivativeGate (x : List Bool) (i j : ℕ) : ℕ :=
  chartGateNumber (targetMachineGateTable x) (chartDifferentialRowPointer (targetMachineGraph
    x) i j)

/-- The derivative pointer reads only polynomially many bits of its two numbered fields. -/
theorem targetMachineDerivativeGate_unary {X : List Bool → List Bool} {I J : List Bool → ℕ}
    (hx : X ∈ FP) (hi : UnaryFn I) (hj : UnaryFn J) :
    UnaryFn (fun x => targetMachineDerivativeGate (X x) (I x) (J x)) := by
  have graph : (targetMachineGraph ∘ X) ∈ FP :=
    mem_FP_comp (f := X) (g := targetMachineGraph) hx targetMachineGraph_mem_FP
  have gates : (targetMachineGateTable ∘ X) ∈ FP :=
    mem_FP_comp (f := X) (g := targetMachineGateTable) hx targetMachineGateTable_mem_FP
  simpa only [targetMachineDerivativeGate, Function.comp_apply] using
    chartGateNumber_unary gates (chartDifferentialRowPointer_mem_FP graph hi hj)

end Sandwich
