import SchubertSandwich.Paper.ConditionalDecoder.MatrixProductTerms
import SchubertSandwich.Paper.ConditionalDecoder.ChartScalarSum

/-! # Accumulate one scalar component for each matrix output address -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- Index the chosen scalar of a complex expression. -/
def complexScalar {ι : Type*} (imaginary : Bool) (z : ComplexWireExpr ι) : RationalWireExpr ι :=
  if imaginary then z.2 else z.1

/-- The complex accumulator is the same right-to-left sum on either scalar. -/
theorem complexScalar_sum {ι : Type*} (b : Bool) (as : List (ComplexWireExpr ι)) :
    complexScalar b (ComplexWireExpr.sum as) = scalarWireSum (as.map (complexScalar b)) := by
  induction as with
  | nil => cases b <;> rfl
  | cons a as ih =>
    simp only [ComplexWireExpr.sum, List.map_cons]
    change complexScalar b (a.add (ComplexWireExpr.sum as)) = .add (complexScalar b a)
      (scalarWireSum (as.map (complexScalar b)))
    rw [← ih]
    cases b <;> rfl

/-- Sum the real or imaginary product contributions using the same ordered index table. -/
def chartMatrixProductEntry (n coordinates extended i j : ℕ) (imaginary : Bool)
    (wires : List Bool) : List Bool :=
  let terms := chartExpressionTable n (fun k => chartMatrixProductTerm n coordinates extended i j k
    imaginary wires)
  let bound := List.replicate (chartBundleBudget extended 1 (4 * n + 1) 4) true
  chartTableRun (fun c => chartBinaryWord c .add) (chartLiteralWord (chartRationalWord 0))
    extended.bits terms bound

/-- Each matrix entry is computed by a bounded number of indexed term reads. -/
theorem chartMatrixProductEntry_mem_FP {N C E I J : List Bool → ℕ} {W : List Bool → List Bool}
    (hn : UnaryFn N) (hc : UnaryFn C) (he : UnaryFn E) (hi : UnaryFn I) (hj : UnaryFn J)
    (hw : W ∈ FP) (imaginary : Bool) :
    (fun x => chartMatrixProductEntry (N x) (C x) (E x) (I x) (J x) imaginary (W x)) ∈ FP := by
  have term := chartMatrixProductTerm_mem_FP (hn.comp pairFst_mem_FP)
    (hi.comp pairFst_mem_FP) (hj.comp pairFst_mem_FP)
    (UnaryFn.length pairSnd_mem_FP) (bits_mem_FP (hc.comp pairFst_mem_FP))
    (bits_mem_FP (he.comp pairFst_mem_FP)) (mem_FP_comp pairFst_mem_FP hw) imaginary
  let entry (x : List Bool) (k : ℕ) := chartMatrixProductTerm (N x) (C x) (E x)
    (I x) (J x) k imaginary (W x)
  have hentry : (fun x => entry (pairFst x) (pairSnd x).length) ∈ FP := by
    simpa only [Nat.fromBitsLE_bits, Function.comp_apply, entry] using term
  have table := chartExpressionTable_mem_FP (Entry := entry) hn hentry
  have cap := chartBundleBudget_unary he (UnaryFn.const 1)
    (((UnaryFn.const 4).mul hn).add (UnaryFn.const 1)) (UnaryFn.const 4)
  exact chartScalarSum_mem_FP (bits_mem_FP he) table cap.mem_FP

end Sandwich
