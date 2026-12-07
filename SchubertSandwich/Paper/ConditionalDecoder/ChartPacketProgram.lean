import SchubertSandwich.Paper.ConditionalDecoder.ChartPacketWords
import SchubertSandwich.Paper.ConditionalDecoder.ChartAdjointTable
import SchubertSandwich.Paper.ConditionalDecoder.ChartMatrixRows
import SchubertSandwich.Paper.ConditionalDecoder.TargetReadoutTable

/-! # Compiler for the chart equations in Lemma 6.27 -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- Assemble the ordered chart of imaginary incidence from the triple and its semicircle packet. -/
def chartPacketPrimal (x : List Bool) : List Bool :=
  let n := chartPacketRank x
  let f := chartPacketFreeCount x
  let F := chartReindexRows n (inputRhoRow (pairFst x)) (chartPacketWord 0 x)
  let G := chartAdjointTable n f (chartPacketWord 1 x)
  let H := chartAdjointTable n f (chartPacketWord 2 x)
  let P := chartDiagonalTable n f (chartPacketTerminalPhase false x)
  let Q := chartDiagonalTable n f (chartPacketTerminalPhase true x)
  chartTargetTable n f (chartMatrixMultiply n f (chartMatrixMultiply n f F P) G)
    (chartMatrixMultiply n f (chartMatrixMultiply n f F Q) H)

/-- Each block of the incidence compiler uses one bounded polynomial-time operation. -/
theorem chartPacketPrimal_mem_FP : chartPacketPrimal ∈ FP := by
  have n := chartPacketRank_unary
  have f := chartPacketFreeCount_unary
  have F := chartReindexRows_mem_FP (R := fun x => inputRhoRow (pairFst x)) n
    (chartPacketWord_mem_FP 0)
    (fun hi => inputRhoRow_unary (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) hi)
  have G := chartAdjointTable_mem_FP n f (chartPacketWord_mem_FP 1)
  have H := chartAdjointTable_mem_FP n f (chartPacketWord_mem_FP 2)
  have P := chartPacketTerminalPhase_mem_FP false
  have Q := chartPacketTerminalPhase_mem_FP true
  exact chartTargetTable_mem_FP n f
    (chartMatrixMultiply_mem_FP n f (chartMatrixMultiply_mem_FP n f F P) G)
    (chartMatrixMultiply_mem_FP n f (chartMatrixMultiply_mem_FP n f F Q) H)

end Sandwich
