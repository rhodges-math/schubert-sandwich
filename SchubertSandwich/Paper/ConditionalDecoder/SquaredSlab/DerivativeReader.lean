import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.DerivativeBits
import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabBasicBranches

/-! # Indexed derivative bits in the decoder request -/

noncomputable section
namespace Sandwich
attribute [local irreducible] chartPacketDifferential targetMachineChartSource
  targetSlabBranchSource targetSlabBranchDimension targetSlabBranchFree targetMachineDerivativeGate
  targetSlabGates targetSlabShiftAt
open Complexity Encodings RelativizedClasses PolynomialSystems

private def derivativeGateCount (x : List Bool) : ℕ :=
  (pairFst (targetSlabGates (pairFst x))).length

private theorem derivativeGateCount_unary : UnaryFn derivativeGateCount :=
  UnaryFn.length (mem_FP_comp
    (mem_FP_comp pairFst_mem_FP targetSlabGates_mem_FP) pairFst_mem_FP)

end Sandwich
