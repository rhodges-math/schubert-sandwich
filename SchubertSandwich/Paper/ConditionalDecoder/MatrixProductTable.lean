import SchubertSandwich.Paper.ConditionalDecoder.MatrixCompileLeaves
import SchubertSandwich.Paper.ConditionalDecoder.MatrixProductEntries
import SchubertSandwich.Paper.ConditionalDecoder.ChartBundleExtension

/-! # Assemble a product circuit by extending its two operand tables -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- Join the stored matrices and compile one new shared product stage. -/
def chartMatrixMultiply (n coordinates : ℕ) (a b : List Bool) : List Bool :=
  let joined := mergeChartWireTables coordinates a b
  let extended := coordinates + (pairFst (pairFst joined)).length
  let entries := orderedMatrixWord n extended (8 * n + 2) fun i j b =>
    chartMatrixProductEntry n coordinates extended i j b (pairSnd joined)
  extendChartWireTable coordinates joined entries

/-- Uniform matrix multiplication compiles bounded sequential scalar accumulators. -/
theorem chartMatrixMultiply_mem_FP {N C : List Bool → ℕ} {F G : List Bool → List Bool}
    (hn : UnaryFn N) (hc : UnaryFn C) (hf : F ∈ FP) (hg : G ∈ FP) :
    (fun x => chartMatrixMultiply (N x) (C x) (F x) (G x)) ∈ FP := by
  let merged x := mergeChartWireTables (C x) (F x) (G x)
  let ext x := C x + (pairFst (pairFst (merged x))).length
  let entry x i j b := chartMatrixProductEntry (N x) (C x) (ext x) i j b (pairSnd (merged x))
  have hbits := bits_mem_FP hc
  have mergedFP : merged ∈ FP := by
    have h := mergeChartWireTables_mem_FP hbits hf hg
    simpa only [merged, Nat.fromBitsLE_bits] using h
  have extFP : UnaryFn ext :=
    hc.add (UnaryFn.length (mem_FP_comp (mem_FP_comp mergedFP pairFst_mem_FP) pairFst_mem_FP))
  have hentry {I J : List Bool → ℕ} (b : Bool) (hi : UnaryFn I) (hj : UnaryFn J) :
      (fun x => entry (pairFst x) (I x) (J x) b) ∈ FP :=
    chartMatrixProductEntry_mem_FP (hn.comp pairFst_mem_FP) (hc.comp pairFst_mem_FP)
      (extFP.comp pairFst_mem_FP) hi hj
      (mem_FP_comp (mem_FP_comp pairFst_mem_FP mergedFP) pairSnd_mem_FP) b
  have entries := orderedMatrixWord_mem_FP (entry := entry) hn extFP
    (((UnaryFn.const 8).mul hn).add (UnaryFn.const 2)) (fun b hi hj => hentry b hi hj)
  have h := extendChartWireTable_mem_FP hbits mergedFP entries
  simpa only [chartMatrixMultiply, merged, ext, entry, Nat.fromBitsLE_bits] using h

end Sandwich
