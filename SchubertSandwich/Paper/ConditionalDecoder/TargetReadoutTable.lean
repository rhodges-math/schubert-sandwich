import SchubertSandwich.Paper.ConditionalDecoder.TargetReadoutTerms
import SchubertSandwich.Paper.ConditionalDecoder.OrderedBundleWords
import SchubertSandwich.Paper.ConditionalDecoder.ChartBundleExtension

/-! # Uniform target publication from a pair of ordered matrix circuits -/

noncomputable section

namespace Sandwich

open Complexity Encodings CompactIncidence

/-- The final target circuit extends the merged matrix program in the paper's coordinate order. -/
def chartTargetTable (n coordinates : ℕ) (left right : List Bool) : List Bool :=
  let joined := mergeChartWireTables coordinates left right
  let extended := coordinates + (pairFst (pairFst joined)).length
  let outputs := orderedBundleWord extended (2 * (n * n)) 3 4 fun k =>
    let a := hermitianCoordinateDecode n (k % (n * n))
    chartHermitianTerm n coordinates extended (k / (n * n)) a.1 a.2 (pairSnd joined)
  extendChartWireTable coordinates joined outputs

/-- The Hermitian wire layout is computed by a bounded output compilation. -/
theorem chartTargetTable_mem_FP {N C : List Bool → ℕ} {A B : List Bool → List Bool}
    (hn : UnaryFn N) (hc : UnaryFn C) (ha : A ∈ FP) (hb : B ∈ FP) :
    (fun x => chartTargetTable (N x) (C x) (A x) (B x)) ∈ FP := by
  have coordinates := bits_mem_FP hc
  have joined : (fun x => mergeChartWireTables (C x) (A x) (B x)) ∈ FP := by
    have raw := mergeChartWireTables_mem_FP coordinates ha hb
    simpa only [Nat.fromBitsLE_bits] using raw
  have ext := hc.add (UnaryFn.length (mem_FP_comp (mem_FP_comp joined pairFst_mem_FP)
    pairFst_mem_FP))
  have term := chartTargetTerm_at_mem_FP hn hc ext (mem_FP_comp joined pairSnd_mem_FP)
  let entry (x : List Bool) (k : ℕ) :=
    let n := N x
    let a := hermitianCoordinateDecode n (k % (n * n))
    let p := mergeChartWireTables (C x) (A x) (B x)
    chartHermitianTerm n (C x) (C x + (pairFst (pairFst p)).length) (k / (n * n)) a.1 a.2
      (pairSnd p)
  have hentry : (fun x => entry (pairFst x) (pairSnd x).length) ∈ FP := term
  have output := orderedBundleWord_mem_FP (E := entry) ext ((UnaryFn.const 2).mul (hn.mul hn))
    (UnaryFn.const 3) (UnaryFn.const 4) hentry
  have final := extendChartWireTable_mem_FP coordinates joined output
  simpa only [chartTargetTable, Nat.fromBitsLE_bits, Function.comp_apply] using final

end Sandwich
