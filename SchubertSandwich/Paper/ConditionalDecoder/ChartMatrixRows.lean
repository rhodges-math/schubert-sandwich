import SchubertSandwich.Paper.ConditionalDecoder.MatrixSavedScalars
import SchubertSandwich.Paper.ConditionalDecoder.ChartBundleWriter

/-! # Reindex only the matrix output labels while preserving all arithmetic gates -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- A row permutation uses the same gate table and rereads the published output addresses. -/
def chartReindexRows (n : ℕ) (row : ℕ → ℕ) (word : List Bool) : List Bool :=
  let table := pairSnd word
  pair (pairFst word) (chartExpressionTable (n * n * 2) fun k =>
    let a := chartMatrixAddress n k
    bitstringListAt table (chartMatrixSaveIndex n 0 (row a.1.1) a.1.2 a.2))

/-- Reindexing is polynomial time when each row lookup preserves unary polynomial time. -/
theorem chartReindexRows_mem_FP {N : List Bool → ℕ} {W : List Bool → List Bool}
    {R : List Bool → ℕ → ℕ} (hn : UnaryFn N) (hw : W ∈ FP)
    (hr : ∀ {I : List Bool → ℕ}, UnaryFn I → UnaryFn (fun x => R (pairFst x) (I x))) :
    (fun x => chartReindexRows (N x) (R x) (W x)) ∈ FP := by
  let I := fun x => (pairSnd x).length
  have hN := hn.comp pairFst_mem_FP
  have hi : UnaryFn I := UnaryFn.length pairSnd_mem_FP
  have row := hr (chartMatrixRow_unary hN hi)
  have col := chartMatrixColumn_unary hN hi
  have pick := chartMatrixImaginary_fpPred (N := fun x => N (pairFst x)) hi
  have table := mem_FP_comp (mem_FP_comp pairFst_mem_FP hw) pairSnd_mem_FP
  have read (b : Bool) := bitstringListAt_mem_FP table
    (chartMatrixSaveIndex_unary hN (UnaryFn.const 0) row col b)
  have entry := FPPred.ite_mem_FP pick (read true) (read false)
  have all := chartExpressionTable_mem_FP ((hn.mul hn).mul (UnaryFn.const 2))
    (Entry := fun x k =>
      let a := chartMatrixAddress (N x) k
      bitstringListAt (pairSnd (W x)) (chartMatrixSaveIndex (N x) 0 (R x a.1.1) a.1.2 a.2))
    (mem_FP_of_eq entry fun x => by
      dsimp only [I]
      cases (chartMatrixAddress (N (pairFst x)) (pairSnd x).length).2 <;> simp)
  exact mem_FP_pair (mem_FP_comp hw pairFst_mem_FP) all

/-- This relabelling does not introduce arithmetic at the fixed first incidence frame. -/
def chartReindexedMatrix {ι : Type*} {n : ℕ} (row : Fin n → Fin n) (M : MatrixWires ι n) :
    MatrixWires ι n :=
  ⟨M.program, fun a => M.output ((row a.1.1, a.1.2), a.2)⟩

/-- The ordered readback retains the exact row permutation of the typed matrix. -/
theorem chartReindexRows_spec {ι : Type*} {n : ℕ} (raw : ℕ → ℕ) (row : Fin n → Fin n)
    (hrow : ∀ i, raw i.val = (row i).val)
    (M : MatrixWires ι n) (index : ι → ℕ) (lits : RationalProgramLiterals M.program) :
    chartReindexRows n raw (chartWireTable M (chartMatrixOrder n) index lits) =
      chartWireTable (chartReindexedMatrix row M) (chartMatrixOrder n) index lits := by
  unfold chartReindexRows
  rw [show pairFst (chartWireTable M (chartMatrixOrder n) index lits) = chartProgramWord
    index lits by
    unfold chartWireTable
    rw [pairFst_pair]]
  change pair (chartProgramWord index lits) _ = pair (chartProgramWord index lits) _
  apply congrArg (pair (chartProgramWord index lits))
  apply chartExpressionTable_spec
  intro t
  obtain ⟨⟨⟨i, j⟩, b⟩, rfl⟩ := (chartMatrixOrder n).surjective t
  rw [chartMatrixAddress_spec]
  dsimp only
  rw [hrow, Equiv.symm_apply_apply]
  have hx : chartMatrixSaveIndex n 0 (row i).val j.val b = (chartMatrixOrder n ((row i, j),
    b)).val := by
    rw [chartMatrixOrder_apply]
    simp [chartMatrixSaveIndex]
  rw [hx, chartWireTable_read]
  rfl

end Sandwich
