import SchubertSandwich.Paper.ConditionalDecoder.ChartBundleFold
import Complexitylib.Classes.P.Iterate

/-! # The bounded backwards loop over the numbered expression table -/

namespace Sandwich

open Complexity Encodings Function

/-- The run keeps the immutable source separate from the descending cursor and output bundle. -/
def chartTableRunState (source cursor acc : List Bool) : List Bool :=
  pair source (pair cursor acc)

/-- A backwards step reads exactly one expression, prepends its gates, and checks its space
budget. -/
def chartTableRunStep (combine : ℕ → List Bool → List Bool → List Bool) (state : List Bool)
    : List Bool :=
  let source := pairFst state
  let chart := pairFst source
  let fields := pairSnd source
  let table := pairFst fields
  let budget := (pairSnd fields).length
  let rest := pairSnd state
  let cursor := (pairFst rest).drop 1
  let acc := pairSnd rest
  chartTableRunState source cursor
    ((combine (Nat.fromBitsLE chart) (bitstringListAt table cursor.length) acc).take budget)

/-- A constant number of reads, one bounded entry lookup and one prepend implement a step. -/
theorem chartTableRunStep_mem_FP (combine : ℕ → List Bool → List Bool → List Bool)
    (hcombine : ∀ {C E W : List Bool → List Bool}, C ∈ FP → E ∈ FP → W ∈ FP →
      (fun x => combine (Nat.fromBitsLE (C x)) (E x) (W x)) ∈ FP) :
    chartTableRunStep combine ∈ FP := by
  have source := pairFst_mem_FP
  have chart := mem_FP_comp source pairFst_mem_FP
  have fields := mem_FP_comp source pairSnd_mem_FP
  have table := mem_FP_comp fields pairFst_mem_FP
  have budget := UnaryFn.length (mem_FP_comp fields pairSnd_mem_FP)
  have rest := pairSnd_mem_FP
  have cursor := drop_mem_FP (mem_FP_comp rest pairFst_mem_FP) (UnaryFn.const 1)
  have pull := bitstringListAt_mem_FP table (UnaryFn.length cursor)
  have acc := mem_FP_comp rest pairSnd_mem_FP
  have next := take_mem_FP (hcombine chart pull acc) budget
  exact mem_FP_pair source (mem_FP_pair cursor next)

/-- The local update preserves the source and changes only the cursor and accumulated table. -/
theorem chartTableRunStep_spec (combine : ℕ → List Bool → List Bool → List Bool)
    (chart table budget cursor acc : List Bool) :
    chartTableRunStep combine (chartTableRunState (pair chart (pair table budget)) cursor acc) =
      chartTableRunState (pair chart (pair table budget)) (cursor.drop 1)
        (List.take budget.length
          (combine (Nat.fromBitsLE chart) (bitstringListAt table (cursor.drop 1).length) acc)) := by
  simp only [chartTableRunStep, chartTableRunState, pairFst_pair, pairSnd_pair]

/-- The output bundle is read after one iteration per input expression. -/
def chartTableRun (combine : ℕ → List Bool → List Bool → List Bool)
    (base chart table budget : List Bool) : List Bool :=
  pairSnd (pairSnd ((chartTableRunStep combine)^[(pairFst table).length]
    (chartTableRunState (pair chart (pair table budget)) (pairFst table) base)))

private theorem chartTableRun_length_le (combine : ℕ → List Bool → List Bool → List Bool)
    (base chart table budget : List Bool) (steps : ℕ) :
    let source := pair chart (pair table budget)
    let start := chartTableRunState source (pairFst table) base
    ((chartTableRunStep combine)^[steps] start).length ≤
      2 * source.length + 2 * (pairFst table).length + budget.length + base.length + 4 := by
  let source := pair chart (pair table budget)
  let start := chartTableRunState source (pairFst table) base
  have invariant (n : ℕ) : ∃ cursor acc,
      (chartTableRunStep combine)^[n] start = chartTableRunState source cursor acc ∧
      cursor.length ≤ (pairFst table).length ∧
      acc.length ≤ budget.length + base.length := by
    induction n with
    | zero =>
      exact ⟨_, _, rfl, le_rfl, Nat.le_add_left _ _⟩
    | succ n ih =>
      obtain ⟨cursor, acc, h, hc, _⟩ := ih
      rw [Function.iterate_succ_apply', h]
      refine ⟨cursor.drop 1, _, chartTableRunStep_spec combine chart table budget cursor acc,
        ?_, ?_⟩
      · rw [List.length_drop]
        exact (Nat.sub_le _ _).trans hc
      · rw [List.length_take]
        exact (Nat.min_le_left _ _).trans (Nat.le_add_right _ _)
  obtain ⟨cursor, acc, h, hc, ha⟩ := invariant steps
  change ((chartTableRunStep combine)^[steps] start).length ≤
    2 * source.length + 2 * (pairFst table).length + budget.length + base.length + 4
  rw [h]
  simp only [chartTableRunState, pair_length]
  omega

/-- The bounded loop is polynomial time for every encoded table, including malformed words. -/
theorem chartTableRun_mem_FP (combine : ℕ → List Bool → List Bool → List Bool) (base : List Bool)
    (hcombine : ∀ {C E W : List Bool → List Bool}, C ∈ FP → E ∈ FP → W ∈ FP →
      (fun x => combine (Nat.fromBitsLE (C x)) (E x) (W x)) ∈ FP)
    {C T B : List Bool → List Bool} (hc : C ∈ FP) (ht : T ∈ FP) (hb : B ∈ FP) :
    (fun x => chartTableRun combine base (C x) (T x) (B x)) ∈ FP := by
  have src := mem_FP_pair hc (mem_FP_pair ht hb)
  have todo := mem_FP_comp ht pairFst_mem_FP
  have init := mem_FP_pair src (mem_FP_pair todo (constFn_mem_FP base))
  have width := (((((UnaryFn.const 2).mul (UnaryFn.length src)).add
    ((UnaryFn.const 2).mul (UnaryFn.length todo))).add (UnaryFn.length hb)).add
      (UnaryFn.const base.length)).add (UnaryFn.const 4)
  have run := iterate_mem_FP (chartTableRunStep_mem_FP combine hcombine) init todo width.mem_FP (by
    intro x n _
    have h := chartTableRun_length_le combine base (C x) (T x) (B x) n
    simpa only [Function.comp_apply, List.length_replicate, chartTableRunState] using h)
  exact mem_FP_comp (mem_FP_comp run pairSnd_mem_FP) pairSnd_mem_FP

/-- The expression-bundle compiler instantiates the bounded backwards loop by gate-table prepend. -/
abbrev chartBundleRun : List Bool → List Bool → List Bool → List Bool :=
  chartTableRun prependChartBundle emptyChartBundle

/-- Each expression is combined with the already compiled suffix in polynomial time. -/
theorem chartBundleRun_mem_FP {C T B : List Bool → List Bool}
    (hc : C ∈ FP) (ht : T ∈ FP) (hb : B ∈ FP) :
    (fun x => chartBundleRun (C x) (T x) (B x)) ∈ FP :=
  chartTableRun_mem_FP _ _ (fun h₁ h₂ h₃ => prependChartBundle_mem_FP h₁ h₂ h₃) hc ht hb

end Sandwich
