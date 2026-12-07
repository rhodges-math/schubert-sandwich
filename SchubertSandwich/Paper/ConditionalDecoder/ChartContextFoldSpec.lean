import SchubertSandwich.Paper.ConditionalDecoder.ChartContextFold
import SchubertSandwich.Paper.ConditionalDecoder.ChartTableLength

/-! # Exact bounded backwards fold over a packed chart context -/

namespace Sandwich

open Complexity Encodings Function

/-- The backwards loop has the same result as the structural expression fold when its
intermediate suffix bundles fit the declared work width. -/
theorem chartContextRun_eq_foldr (combine : List Bool → List Bool → List Bool → List Bool)
    (base : List Bool) (context : List Bool) (entries : List (List Bool)) (budget : List Bool)
    (fit : ∀ skipped ≤ entries.length,
      ((entries.drop skipped).foldr (combine context) base).length ≤ budget.length) :
    chartContextRun combine base context (bitstringListCode entries) budget =
      entries.foldr (combine context) base := by
  let table := bitstringListCode entries
  let source := pair context (pair table budget)
  let init := chartContextRunState source (List.replicate entries.length true) base
  have hcount : pairFst table = List.replicate entries.length true := by
    simp [table, bitstringListCode]
  have step (time : ℕ) (ht : time ≤ entries.length) :
      (chartContextRunStep combine)^[time] init =
        chartContextRunState source (List.replicate (entries.length - time) true)
          ((entries.drop (entries.length - time)).foldr (combine context) base) := by
    induction time with
    | zero =>
      simp [init]
    | succ time ih =>
      let j := entries.length - (time + 1)
      have hj : j < entries.length := by dsimp [j]; omega
      have hrest : entries.length - time = j + 1 := by dsimp [j]; omega
      rw [Function.iterate_succ_apply', ih (by omega)]
      unfold source
      rw [chartContextRunStep_spec]
      simp only [hrest, List.drop_replicate, Nat.add_sub_cancel, List.length_replicate]
      rw [show bitstringListAt table j = entries[j] from bitstringListAt_getElem entries j hj]
      change chartContextRunState _ _ ((combine context entries[j]
        ((entries.drop (j + 1)).foldr (combine context) base)).take budget.length)
        = chartContextRunState _ _ ((entries.drop j).foldr _ _)
      rw [List.drop_eq_getElem_cons hj, List.foldr_cons]
      have hw := fit j hj.le
      rw [List.drop_eq_getElem_cons hj, List.foldr_cons] at hw
      rw [List.take_of_length_le hw]
  unfold chartContextRun
  change pairSnd (pairSnd ((chartContextRunStep combine)^[(pairFst table).length]
    (chartContextRunState source (pairFst table) base))) = _
  rw [hcount, List.length_replicate]
  change pairSnd (pairSnd ((chartContextRunStep combine)^[entries.length] init)) = _
  rw [step _ le_rfl, Nat.sub_self, List.drop_zero]
  simp [chartContextRunState]

end Sandwich
