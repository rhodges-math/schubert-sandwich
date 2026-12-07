import SchubertSandwich.Paper.ConditionalDecoder.MatrixCompileLeaves
import SchubertSandwich.Paper.ConditionalDecoder.MatrixSavedScalars
import SchubertSandwich.Paper.ConditionalDecoder.ChartBundleExtension

/-! # Conjugate transpose in the shared chart program -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- Interchange the row and column and negate the old imaginary scalar in one bounded stage. -/
def chartAdjointTable (n coordinates : ℕ) (old : List Bool) : List Bool :=
  let saved := pairSnd old
  let extended := coordinates + (pairFst (pairFst old)).length
  let entries := orderedMatrixWord n extended 2 fun i j b =>
    let word := chartMatrixSavedScalar n coordinates 0 j i b saved
    if b then chartBinaryWord extended .sub (chartLiteralWord (chartRationalWord 0)) word else word
  extendChartWireTable coordinates old entries

/-- The conjugate transpose is uniform in the rank and both wire-number bounds. -/
theorem chartAdjointTable_mem_FP {N C : List Bool → ℕ} {T : List Bool → List Bool}
    (hn : UnaryFn N) (hc : UnaryFn C) (ht : T ∈ FP) :
    (fun x => chartAdjointTable (N x) (C x) (T x)) ∈ FP := by
  let extended : List Bool → ℕ := fun x => C x + (pairFst (pairFst (T x))).length
  have hE : UnaryFn extended := hc.add (UnaryFn.length
    (mem_FP_comp (mem_FP_comp ht pairFst_mem_FP) pairFst_mem_FP))
  let entry (z : List Bool) (i j : ℕ) (b : Bool) :=
    let w := chartMatrixSavedScalar (N z) (C z) 0 j i b (pairSnd (T z))
    if b then chartBinaryWord (extended z) .sub (chartLiteralWord (chartRationalWord 0)) w else w
  have hentry {I J : List Bool → ℕ} (b : Bool) (hi : UnaryFn I) (hj : UnaryFn J) :
      (fun x => entry (pairFst x) (I x) (J x) b) ∈ FP := by
    have old := chartMatrixSavedScalar_mem_FP (hn.comp pairFst_mem_FP) (UnaryFn.const 0) hj hi
      (bits_mem_FP (hc.comp pairFst_mem_FP))
      (mem_FP_comp (mem_FP_comp pairFst_mem_FP ht) pairSnd_mem_FP) b
    simp only [Nat.fromBitsLE_bits, Function.comp_apply] at old
    have changeSign := chartBinaryWord_mem_FP .sub (bits_mem_FP (hE.comp pairFst_mem_FP))
      (constFn_mem_FP (chartLiteralWord (chartRationalWord 0))) old
    cases b with
    | false => exact old
    | true => simpa [entry, Nat.fromBitsLE_bits] using changeSign
  have entries := orderedMatrixWord_mem_FP (entry := entry) hn hE (UnaryFn.const 2) (fun b hi hj =>
    hentry b hi hj)
  have result := extendChartWireTable_mem_FP (bits_mem_FP hc) ht entries
  simpa only [Nat.fromBitsLE_bits, extended, chartAdjointTable, Function.comp_apply] using result

end Sandwich
