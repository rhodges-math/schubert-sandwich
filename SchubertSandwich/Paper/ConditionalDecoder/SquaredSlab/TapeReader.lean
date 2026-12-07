import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.MachineHeader
import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.CoefficientReader
import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.Relations
import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabLiteralWorker

/-! # The virtual input tape for exact admissible-normal tests -/

noncomputable section

namespace Sandwich

open Complexity Encodings PolynomialSystems

attribute [local irreducible]
  targetMachineChartSource targetMachineGateTable targetSlabLiteralSource

/-- Read a coefficient-free relation bit using the compact atom labels. -/
def squaredSlabRelationWorker (x : List Bool) : List Bool :=
  let source := targetSlabLiteralSource (pairFst x)
  let payload := pairSnd x
  let free := chartPacketFreeCount (targetMachineChartSource source)
  let gates := (pairFst (targetMachineGateTable source)).length
  let dim := targetMachineDimension source
  [false, squaredSlabRelationLiteral free gates dim (Nat.fromBitsLE (pairFst payload))
    (Nat.fromBitsLE (pairSnd payload))]

/-- Relation bits are computed from the short metadata and the binary address. -/
theorem squaredSlabRelationWorker_mem_FP : squaredSlabRelationWorker ∈ FP := by
  have source := mem_FP_comp (f := pairFst) (g := targetSlabLiteralSource)
    pairFst_mem_FP targetSlabLiteralSource_mem_FP
  have chart := mem_FP_comp (g := targetMachineChartSource) source targetMachineChartSource_mem_FP
  have gate := mem_FP_comp (g := targetMachineGateTable) source targetMachineGateTable_mem_FP
  have free := bits_mem_FP (chartPacketFreeCount_unary.comp chart)
  have gates := bits_mem_FP (UnaryFn.length (mem_FP_comp gate pairFst_mem_FP))
  have dim := bits_mem_FP (targetMachineDimension_unary.comp source)
  have atom := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have bit := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have h := squaredSlabRelationLiteral_mem_FP free gates dim atom bit
  unfold squaredSlabRelationWorker
  simpa only [Function.comp_apply, Nat.fromBitsLE_bits, List.singleton_append] using
    Cobham.appendFn_mem_FP (constFn_mem_FP [false]) h

end Sandwich
