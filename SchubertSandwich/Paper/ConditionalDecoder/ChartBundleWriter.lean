import SchubertSandwich.Paper.ConditionalDecoder.ChartBundleBudget

/-! # Compile a polynomial-size sequence from its computed indexed entry writer -/

namespace Sandwich

open Complexity Encodings LinearProgramming

/-- Materialize the compiled expressions in their canonical number order. -/
def chartExpressionTable (count : ℕ) (entry : ℕ → List Bool) : List Bool :=
  pair (List.replicate count true) ((List.range count).flatMap fun i => pair (entry i) [])

/-- The table writer performs one polynomial-time call per bounded index. -/
theorem chartExpressionTable_mem_FP {N : List Bool → ℕ} {Entry : List Bool → ℕ → List Bool}
    (hn : UnaryFn N) (he : (fun x => Entry (pairFst x) (pairSnd x).length) ∈ FP) :
    (fun x => chartExpressionTable (N x) (Entry x)) ∈ FP :=
  mem_FP_pair hn.mem_FP (flatMap_range_mem_FP' (e := fun x i => pair (Entry x i) []) hn
    (mem_FP_pair he (constFn_mem_FP [])))

/-- The raw indexed writer produces exactly the list of all entries with their delimiters. -/
theorem chartExpressionTable_spec {count : ℕ} (entry : ℕ → List Bool) (typedEntry : Fin count
    → List Bool)
    (he : ∀ i : Fin count, entry i.val = typedEntry i) :
    chartExpressionTable count entry = bitstringListCode (List.ofFn typedEntry) := by
  have hmap : (List.range count).map entry = List.ofFn typedEntry := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi' : i < count := by simpa using hi
      rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact he ⟨i, hi'⟩
  simp only [chartExpressionTable, bitstringListCode, List.length_ofFn]
  rw [bitstringListBody, ← hmap, List.flatMap_map]

/-- Read each local expression, then compile the complete bundle within its unary space guard. -/
theorem compileChartExpressionTable_mem_FP {C N G B : List Bool → ℕ} {Entry : List Bool → ℕ
    → List Bool}
    (hc : UnaryFn C) (hn : UnaryFn N) (hg : UnaryFn G) (hb : UnaryFn B)
    (he : (fun x => Entry (pairFst x) (pairSnd x).length) ∈ FP) :
    (fun x => chartBundleRun (C x).bits (chartExpressionTable (N x) (Entry x))
      (List.replicate (chartBundleBudget (C x) (N x) (G x) (B x)) true)) ∈ FP :=
  chartBundleRun_mem_FP (bits_mem_FP hc) (chartExpressionTable_mem_FP hn he)
    (chartBundleBudget_unary hc hn hg hb).mem_FP

end Sandwich
