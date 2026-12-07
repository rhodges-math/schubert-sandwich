import SchubertSandwich.Paper.ConditionalDecoder.ChartContextFoldSpec
import SchubertSandwich.Paper.ConditionalDecoder.ChartTangentTable

/-! # Forward sweep of the original gate order with bounded pointer tables -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- Produce the reverse descriptor table by direct index lookups. -/
def reverseChartTable (table : List Bool) : List Bool :=
  let n := (pairFst table).length
  chartExpressionTable n (fun i => bitstringListAt table (n - (i + 1)))

private theorem reverseChartTable_mem_FP {T : List Bool → List Bool} (ht : T ∈ FP) :
    (fun x => reverseChartTable (T x)) ∈ FP := by
  let n x := (pairFst (T x)).length
  have hn : UnaryFn n := UnaryFn.length (mem_FP_comp ht pairFst_mem_FP)
  have hi := (hn.comp pairFst_mem_FP).sub ((UnaryFn.length pairSnd_mem_FP).add (UnaryFn.const 1))
  exact chartExpressionTable_mem_FP hn (bitstringListAt_mem_FP (mem_FP_comp pairFst_mem_FP ht) hi)

/-- A canonical coded table is visited in reverse index order. -/
theorem reverseChartTable_spec (words : List (List Bool)) :
    reverseChartTable (bitstringListCode words) = bitstringListCode words.reverse := by
  unfold reverseChartTable
  simp only [bitstringListCode, pairFst_pair, List.length_replicate]
  change chartExpressionTable words.length (fun i =>
    bitstringListAt (bitstringListCode words) (words.length - (i + 1))) = bitstringListCode
      words.reverse
  have he : List.ofFn (fun i : Fin words.length => words.reverse[i.val]'(by simp)) =
      words.reverse := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      rw [List.getElem_ofFn]
  rw [← he]
  apply chartExpressionTable_spec
  intro i
  rw [List.getElem_reverse, bitstringListAt_getElem]
  · congr 1
    omega
  · have hi := i.isLt
    have hn : 0 < words.length := Nat.zero_lt_of_lt hi
    omega

/-- Bound the arithmetic descriptors and all rows by a polynomial in the free and original gate
counts. -/
def chartTangentBudget (coordinates gates : ℕ) : ℕ :=
  let total := gates + (8 * coordinates) * gates
  let width := coordinates + total + 5
  let program := (6 * width + 22) * total + 2
  let row := (2 * width + 6) * coordinates + 2
  2 * program + (2 * row + 4) * gates + 4

/-- The working bound can be materialized from two unary fields. -/
theorem chartTangentBudget_unary {C G : List Bool → ℕ} (hc : UnaryFn C) (hg : UnaryFn G) :
    UnaryFn (fun x => chartTangentBudget (C x) (G x)) := by
  have n := hg.add (((UnaryFn.const 8).mul hc).mul hg)
  have width := (hc.add n).add (UnaryFn.const 5)
  have prog := ((((UnaryFn.const 6).mul width).add (UnaryFn.const 22)).mul n).add (UnaryFn.const 2)
  have row := ((((UnaryFn.const 2).mul width).add (UnaryFn.const 6)).mul hc).add (UnaryFn.const 2)
  exact (((UnaryFn.const 2).mul prog).add
    ((((UnaryFn.const 2).mul row).add (UnaryFn.const 4)).mul hg)).add (UnaryFn.const 4)

/-- Extract the immutable coordinate count before appending one derivative row. -/
def chartTangentCombine (c gate acc : List Bool) : List Bool :=
  chartTangentRow c.length gate acc

/-- The sweep never expands gate values and retains the primal descriptors and all derivative
pointers. -/
def chartTangentRun (coordinates : ℕ) (program : List Bool) : List Bool :=
  chartContextRun chartTangentCombine (pair program (bitstringListCode [])) (List.replicate
    coordinates true)
    (reverseChartTable program) (List.replicate (chartTangentBudget coordinates (pairFst
      program).length) true)

/-- The sweep is a polynomial-time graph transformation, including for arbitrary encoded tables. -/
theorem chartTangentRun_mem_FP {C : List Bool → ℕ} {T : List Bool → List Bool}
    (hc : UnaryFn C) (ht : T ∈ FP) : (fun x => chartTangentRun (C x) (T x)) ∈ FP := by
  have hsize := UnaryFn.length (mem_FP_comp ht pairFst_mem_FP)
  have cap := chartTangentBudget_unary hc hsize
  apply chartContextRun_mem_FP chartTangentCombine (hc := hc.mem_FP)
    (ht := reverseChartTable_mem_FP ht) (hb := cap.mem_FP)
    (he := mem_FP_pair ht (constFn_mem_FP (bitstringListCode [])))
  intro B G A hb hg ha
  exact chartTangentRow_mem_FP (UnaryFn.length hb) hg ha

end Sandwich
