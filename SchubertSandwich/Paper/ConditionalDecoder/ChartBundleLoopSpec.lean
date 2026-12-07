import SchubertSandwich.Paper.ConditionalDecoder.ChartBundleLoop
import SchubertSandwich.Paper.ConditionalDecoder.ChartTableLength

/-! # A fitting suffix bundle is never truncated by the backwards loop -/

namespace Sandwich

open Complexity Encodings Function

/-- The backwards loop has the same result as the structural expression fold when its
intermediate suffix bundles fit the declared work width. -/
theorem chartTableRun_eq_foldr (combine : ℕ → List Bool → List Bool → List Bool)
    (base : List Bool) (coordinates : ℕ) (entries : List (List Bool)) (budget : List Bool)
    (fit : ∀ skipped ≤ entries.length,
      ((entries.drop skipped).foldr (combine coordinates) base).length ≤ budget.length) :
    chartTableRun combine base coordinates.bits (bitstringListCode entries) budget =
      entries.foldr (combine coordinates) base := by
  let table := bitstringListCode entries
  let source := pair coordinates.bits (pair table budget)
  let init := chartTableRunState source (List.replicate entries.length true) base
  have hcount : pairFst table = List.replicate entries.length true := by
    simp [table, bitstringListCode]
  have step (time : ℕ) (ht : time ≤ entries.length) :
      (chartTableRunStep combine)^[time] init =
        chartTableRunState source (List.replicate (entries.length - time) true)
          ((entries.drop (entries.length - time)).foldr (combine coordinates) base) := by
    induction time with
    | zero =>
      simp [init]
    | succ time ih =>
      let j := entries.length - (time + 1)
      have hj : j < entries.length := by dsimp [j]; omega
      have hrest : entries.length - time = j + 1 := by dsimp [j]; omega
      rw [Function.iterate_succ_apply', ih (by omega)]
      unfold source
      rw [chartTableRunStep_spec]
      simp only [hrest, List.drop_replicate, Nat.add_sub_cancel, List.length_replicate,
        Nat.fromBitsLE_bits]
      rw [show bitstringListAt table j = entries[j] from bitstringListAt_getElem entries j hj]
      change chartTableRunState _ _ ((combine coordinates entries[j]
        ((entries.drop (j + 1)).foldr (combine coordinates) base)).take budget.length)
        = chartTableRunState _ _ ((entries.drop j).foldr _ _)
      rw [List.drop_eq_getElem_cons hj, List.foldr_cons]
      have hw := fit j hj.le
      rw [List.drop_eq_getElem_cons hj, List.foldr_cons] at hw
      rw [List.take_of_length_le hw]
  unfold chartTableRun
  change pairSnd (pairSnd ((chartTableRunStep combine)^[(pairFst table).length]
    (chartTableRunState source (pairFst table) base))) = _
  rw [hcount, List.length_replicate]
  change pairSnd (pairSnd ((chartTableRunStep combine)^[entries.length] init)) = _
  rw [step _ le_rfl, Nat.sub_self, List.drop_zero]
  simp [chartTableRunState]

/-- The fitting bounded compiler applied to an ordered expression table gives its typed wire
bundle. -/
theorem chartBundleRun_compile {ι : Type*} {count : ℕ} (es : Fin count → RationalWireExpr ι)
    (coordinates : ℕ) (index : ι → ℕ) (hindex : ∀ i, index i < coordinates) (budget : List Bool)
    (fit : let entries := List.ofFn fun i => (es i).compile.chartCode index (es i).compileLiterals
      ∀ skipped ≤ count,
      ((entries.drop skipped).foldr (prependChartBundle coordinates) emptyChartBundle).length
        ≤ budget.length) :
    let entries := List.ofFn fun i => (es i).compile.chartCode index (es i).compileLiterals
    chartBundleRun coordinates.bits (bitstringListCode entries) budget =
      chartBundleWord (WireBundle.compile es) index (WireBundle.compileLiterals es) := by
  dsimp only at fit ⊢
  rw [chartBundleRun, chartTableRun_eq_foldr, chartBundleFold_spec index coordinates hindex]
  intro skipped h
  exact fit skipped (by simpa only [List.length_ofFn] using h)

end Sandwich
