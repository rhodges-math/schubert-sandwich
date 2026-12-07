import SchubertSandwich.Permutations.Statistics.TwoCoverWeightsReverse
import SchubertSandwich.Permutations.Statistics.TwoCoverWeightsForward

/-! # Weighted sums in the reverse cyclic orientation

Path reversal exchanges the two edges and preserves their symmetric cut weight.
It also preserves the column condition, so the forward identity gives the reverse one.
-/

namespace Schubert.FinPermutation

open Equiv Equiv.Perm
open scoped BigOperators

/-- Reversing all increasing paths preserves the complete symmetric root-weight sum. -/
theorem twoCover_sum_reverse {n : ℕ} (cut : Fin (n - 1)) (u w : Perm (Fin n)) :
    (∑ e : Fin n × Fin n, ∑ f : Fin n × Fin n,
      if TwoCoverPath u w e f then twoCoverWeight cut e f else 0) =
    (∑ e : Fin n × Fin n, ∑ f : Fin n × Fin n,
      if TwoCoverPath (w.trans Fin.revPerm) (u.trans Fin.revPerm) e f
        then twoCoverWeight cut e f else 0) := by
  classical
  calc
    _ = ∑ e : Fin n × Fin n, ∑ f : Fin n × Fin n,
        if TwoCoverPath (w.trans Fin.revPerm) (u.trans Fin.revPerm) f e
          then twoCoverWeight cut e f else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro f _
      simp only [twoCoverPath_reverse_iff u w e f]
    _ = ∑ f : Fin n × Fin n, ∑ e : Fin n × Fin n,
        if TwoCoverPath (w.trans Fin.revPerm) (u.trans Fin.revPerm) f e
          then twoCoverWeight cut f e else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      apply Finset.sum_congr rfl
      intro e _
      simp only [twoCoverWeight_comm]
    _ = _ := rfl

/-- The rank-two weighted identity also holds for the reverse three-cycle endpoint. -/
theorem twoCover_sum_backward {n : ℕ} (cut : Fin (n - 1)) (u : Perm (Fin n))
    (a b c : Fin n) (hab : a < b) (hbc : b < c) :
    (∑ e : Fin n × Fin n, ∑ f : Fin n × Fin n,
      if TwoCoverPath u ((u * swap b c) * swap a b) e f then twoCoverWeight cut e f else 0) =
      if ColumnPieriStep cut u ((u * swap b c) * swap a b) then 2 else 0 := by
  let w := (u * swap b c) * swap a b
  change (∑ e : Fin n × Fin n, ∑ f : Fin n × Fin n,
      if TwoCoverPath u w e f then twoCoverWeight cut e f else 0) =
    if ColumnPieriStep cut u w then 2 else 0
  rw [twoCover_sum_reverse]
  have hp := twoSwap_reverse_endpoint u w (b, c) (a, b) rfl
  have hf := twoCover_sum_forward cut (w.trans Fin.revPerm) a b c hab hbc
  simpa only [← hp, ← columnPieriStep_reverse_iff cut u w] using hf

end Schubert.FinPermutation
