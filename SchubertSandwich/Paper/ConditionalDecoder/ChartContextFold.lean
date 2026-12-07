import SchubertSandwich.Paper.ConditionalDecoder.ChartBundleFold
import Complexitylib.Classes.P.Iterate

/-! # The same bounded backwards loop with an immutable packed context -/

namespace Sandwich

open Complexity Encodings Function

/-- The run keeps the immutable source separate from the descending cursor and output bundle. -/
def chartContextRunState (source cursor acc : List Bool) : List Bool :=
  pair source (pair cursor acc)

/-- A backwards step reads exactly one expression, prepends its gates, and checks its space
budget. -/
def chartContextRunStep (combine : List Bool → List Bool → List Bool → List Bool) (state : List
    Bool) : List Bool :=
  let source := pairFst state
  let chart := pairFst source
  let fields := pairSnd source
  let table := pairFst fields
  let budget := (pairSnd fields).length
  let rest := pairSnd state
  let cursor := (pairFst rest).drop 1
  let acc := pairSnd rest
  chartContextRunState source cursor
    ((combine chart (bitstringListAt table cursor.length) acc).take budget)

/-- A constant number of reads, one bounded entry lookup and one prepend implement a step. -/
theorem chartContextRunStep_mem_FP (combine : List Bool → List Bool → List Bool → List Bool)
    (hcombine : ∀ {C E W : List Bool → List Bool}, C ∈ FP → E ∈ FP → W ∈ FP →
      (fun x => combine (C x) (E x) (W x)) ∈ FP) :
    chartContextRunStep combine ∈ FP := by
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
theorem chartContextRunStep_spec (combine : List Bool → List Bool → List Bool → List Bool)
    (chart table budget cursor acc : List Bool) :
    chartContextRunStep combine (chartContextRunState (pair chart (pair table budget)) cursor acc) =
      chartContextRunState (pair chart (pair table budget)) (cursor.drop 1)
        (List.take budget.length
          (combine chart (bitstringListAt table (cursor.drop 1).length) acc)) := by
  simp only [chartContextRunStep, chartContextRunState, pairFst_pair, pairSnd_pair]

/-- The output bundle is read after one iteration per input expression. -/
def chartContextRun (combine : List Bool → List Bool → List Bool → List Bool)
    (base chart table budget : List Bool) : List Bool :=
  pairSnd (pairSnd ((chartContextRunStep combine)^[(pairFst table).length]
    (chartContextRunState (pair chart (pair table budget)) (pairFst table) base)))

private theorem chartContextRun_length_le (combine : List Bool → List Bool → List Bool → List Bool)
    (base chart table budget : List Bool) (steps : ℕ) :
    let source := pair chart (pair table budget)
    let start := chartContextRunState source (pairFst table) base
    ((chartContextRunStep combine)^[steps] start).length ≤
      2 * source.length + 2 * (pairFst table).length + budget.length + base.length + 4 := by
  let source := pair chart (pair table budget)
  let start := chartContextRunState source (pairFst table) base
  have invariant (n : ℕ) : ∃ cursor acc,
      (chartContextRunStep combine)^[n] start = chartContextRunState source cursor acc ∧
      cursor.length ≤ (pairFst table).length ∧
      acc.length ≤ budget.length + base.length := by
    induction n with
    | zero =>
      exact ⟨_, _, rfl, le_rfl, Nat.le_add_left _ _⟩
    | succ n ih =>
      obtain ⟨cursor, acc, h, hc, _⟩ := ih
      rw [Function.iterate_succ_apply', h]
      refine ⟨cursor.drop 1, _, chartContextRunStep_spec combine chart table budget cursor acc,
        ?_, ?_⟩
      · rw [List.length_drop]
        exact (Nat.sub_le _ _).trans hc
      · rw [List.length_take]
        exact (Nat.min_le_left _ _).trans (Nat.le_add_right _ _)
  obtain ⟨cursor, acc, h, hc, ha⟩ := invariant steps
  change ((chartContextRunStep combine)^[steps] start).length ≤
    2 * source.length + 2 * (pairFst table).length + budget.length + base.length + 4
  rw [h]
  simp only [chartContextRunState, pair_length]
  omega

/-- The bounded loop is polynomial time for every encoded table, including malformed words. -/
theorem chartContextRun_mem_FP (combine : List Bool → List Bool → List Bool → List Bool)
    (hcombine : ∀ {C E W : List Bool → List Bool}, C ∈ FP → E ∈ FP → W ∈ FP →
      (fun x => combine (C x) (E x) (W x)) ∈ FP)
    {C T B E : List Bool → List Bool} (hc : C ∈ FP) (ht : T ∈ FP) (hb : B ∈ FP) (he : E ∈ FP) :
    (fun x => chartContextRun combine (E x) (C x) (T x) (B x)) ∈ FP := by
  have src := mem_FP_pair hc (mem_FP_pair ht hb)
  have todo := mem_FP_comp ht pairFst_mem_FP
  have init := mem_FP_pair src (mem_FP_pair todo he)
  have width := (((((UnaryFn.const 2).mul (UnaryFn.length src)).add
    ((UnaryFn.const 2).mul (UnaryFn.length todo))).add (UnaryFn.length hb)).add
      (UnaryFn.length he)).add (UnaryFn.const 4)
  have run := iterate_mem_FP (chartContextRunStep_mem_FP combine hcombine) init todo
    width.mem_FP (by
    intro x n _
    have h := chartContextRun_length_le combine (E x) (C x) (T x) (B x) n
    simpa only [Function.comp_apply, List.length_replicate, chartContextRunState] using h)
  exact mem_FP_comp (mem_FP_comp run pairSnd_mem_FP) pairSnd_mem_FP

end Sandwich
