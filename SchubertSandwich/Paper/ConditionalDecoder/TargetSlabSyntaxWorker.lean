import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabAtomWorker
import SchubertSandwich.Paper.ConditionalDecoder.SlabSyntaxLiterals

/-! # Polynomial-time readers of the relation flags and preorder formula nodes -/

noncomputable section

namespace Sandwich

attribute [local irreducible] chartPacketDifferential targetMachineChartSource

open Complexity Encodings PolynomialSystems

/-- A literal request consists of the record metadata and the free numerical offset. -/
def targetSlabLiteralSource (x : List Bool) : List Bool := pairFst (pairFst x)

/-- The literal reader's source packet is the same as the record's fixed prefix. -/
theorem targetSlabLiteralSource_mem_FP : targetSlabLiteralSource ∈ FP :=
  mem_FP_comp pairFst_mem_FP pairFst_mem_FP

end Sandwich
