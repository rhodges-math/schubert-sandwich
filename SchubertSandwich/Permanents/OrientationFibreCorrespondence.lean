import SchubertSandwich.Permanents.OrientationFibreReads
import SchubertSandwich.Permanents.OrientationPairIndex

/-! # Finite meaning of padded fibre prefix sums

The bounded natural scan sums exactly the finite variable-fibre sizes. Each padded block is
nonempty, so its two prefix endpoints identify its variable uniquely.
-/

namespace Permanents

open scoped BigOperators

/-- Every padded variable block has at least one pair. -/
theorem paddedFibrePrefix_strictMono (occurrences : ℕ) (label : ℕ → ℕ) :
    StrictMono (fun stop => paddedFibrePrefix stop occurrences label) := by
  apply strictMono_nat_of_lt_succ
  intro stop
  simp only [paddedFibrePrefix, Finset.sum_range_succ]
  exact Nat.lt_add_of_pos_right (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _))

/-- A prefix has exactly the sum of the corresponding bounded finite variable fibres. -/
theorem paddedFibrePrefix_eq_finite {occurrences variableCount : ℕ}
    (label : Fin occurrences → Fin variableCount) (read : ℕ → ℕ)
    (hread : ∀ j : Fin occurrences, read j.val = (label j).val)
    (stop : ℕ) (hstop : stop ≤ variableCount) :
    paddedFibrePrefix stop occurrences read =
      ∑ var : Fin variableCount, if var.val < stop then max (fibreCount label var) 1 else 0 := by
  let weight := fun var => max (rawFibreCount occurrences read var) 1
  have hfilter :
      (Finset.range variableCount).filter (fun var => var < stop) = Finset.range stop := by
    ext var
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  calc
    _ = ∑ var : Fin variableCount, if var.val < stop then weight var.val else 0 := by
      have hsum : (∑ var : Fin variableCount, if var.val < stop then weight var.val else 0) =
          ∑ var ∈ Finset.range variableCount, if var < stop then weight var else 0 :=
        Fin.sum_univ_eq_sum_range (fun var => if var < stop then weight var else 0) variableCount
      rw [hsum]
      rw [← Finset.sum_filter, hfilter]
      rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro var _
      dsimp only [weight]
      rw [rawFibreCount_eq_fibreCount label read hread var]

/-- Only one padded block can contain a requested ordinal. -/
theorem paddedFibrePrefix_interval_unique (occurrences : ℕ) (label : ℕ → ℕ)
    {left right ordinal : ℕ}
    (hleft : paddedFibrePrefix left occurrences label ≤ ordinal ∧
      ordinal < paddedFibrePrefix (left + 1) occurrences label)
    (hright : paddedFibrePrefix right occurrences label ≤ ordinal ∧
      ordinal < paddedFibrePrefix (right + 1) occurrences label) : left = right := by
  have hmono := (paddedFibrePrefix_strictMono occurrences label).monotone
  rcases lt_trichotomy left right with hlt | heq | hgt
  · have h := hmono (Nat.succ_le_of_lt hlt)
    change paddedFibrePrefix (left + 1) occurrences label ≤
      paddedFibrePrefix right occurrences label at h
    omega
  · exact heq
  · have h := hmono (Nat.succ_le_of_lt hgt)
    change paddedFibrePrefix (right + 1) occurrences label ≤
      paddedFibrePrefix left occurrences label at h
    omega

end Permanents
