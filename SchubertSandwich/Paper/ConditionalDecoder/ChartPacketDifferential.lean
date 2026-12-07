import SchubertSandwich.Paper.ConditionalDecoder.ChartPacketProgram
import SchubertSandwich.Paper.ConditionalDecoder.ChartTangentRun

/-! # Attach the uniform tangent program to the compiled chart -/

noncomputable section

namespace Sandwich

open Complexity Encodings

private def attachChartDerivatives (packed : List Bool) : List Bool :=
  let primal := pairSnd packed
  pair (chartTangentRun (pairFst packed).length (pairFst primal)) (pairSnd primal)

private theorem attachChartDerivatives_mem_FP : attachChartDerivatives ∈ FP := by
  let gates := pairFst ∘ pairSnd
  let target := pairSnd ∘ pairSnd
  have hg : gates ∈ FP := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have ht : target ∈ FP := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have compiled := chartTangentRun_mem_FP (UnaryFn.length pairFst_mem_FP) hg
  exact mem_FP_pair compiled ht

/-- Add the derivative rows to the arithmetic table and keep its selected target pointers. -/
def chartPacketDifferential (x : List Bool) : List Bool :=
  attachChartDerivatives (pair (List.replicate (chartPacketFreeCount x) true) (chartPacketPrimal x))

/-- The full chart with its derivative descriptors is written from the same two original fields. -/
theorem chartPacketDifferential_mem_FP : chartPacketDifferential ∈ FP :=
  mem_FP_comp (mem_FP_pair chartPacketFreeCount_unary.mem_FP chartPacketPrimal_mem_FP)
    attachChartDerivatives_mem_FP

/-- Derivative compilation preserves the named target pointers in its right field. -/
theorem chartPacketDifferential_eq (x : List Bool) :
    let primal := chartPacketPrimal x
    chartPacketDifferential x =
      pair (chartTangentRun (chartPacketFreeCount x) (pairFst primal)) (pairSnd primal) := by
  simp [chartPacketDifferential, attachChartDerivatives]

end Sandwich
