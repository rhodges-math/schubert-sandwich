import SchubertSandwich.Paper.ConditionalTargetDecoding

/-! # Schedule step bounds -/

namespace Sandwich

/-- A nonfinal advance is at least one and at least any lower bound on the score gap
divided by four times the dimension. -/
theorem targetNonfinalAdvance_ge {d L s g : ℕ} (hd : 0 < d)
    (hnext : s + targetAdvanceLength d L s g ≤ L)
    {distance : ℝ} (hgap : distance ≤ g) :
    max (1 : ℝ) (distance / (4 * d)) ≤ (targetAdvanceLength d L s g : ℝ) := by
  have hdR : 0 < (4 * (d : ℝ)) := by positivity
  have hvalid := (targetAdvance_valid (L := L) (s := s) (g := g) hd).1
  apply max_le (by exact_mod_cast hvalid)
  apply (div_le_iff₀ hdR).mpr
  by_cases hg : g < 4 * d
  · rw [targetAdvanceLength, ite_eq_left hg, Nat.cast_one, one_mul]
    exact hgap.trans (by exact_mod_cast hg.le)
  let q := g / (2 * d)
  have hqpos : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * d)).mpr (by omega)
  have hraw : q ≤ L - s + 1 := by
    by_contra hn
    have hclip : targetAdvanceLength d L s g = L - s + 1 := by
      rw [targetAdvanceLength, ite_eq_right hg]
      exact min_eq_left (le_of_not_ge hn)
    omega
  have hq : targetAdvanceLength d L s g = q := by
    rw [targetAdvanceLength, ite_eq_right hg]
    exact min_eq_right hraw
  rw [hq]
  have he := Nat.div_add_mod g (2 * d)
  have hm := Nat.mod_lt g (by omega : 0 < 2 * d)
  have hbound : g ≤ q * (4 * d) := by
    calc
      _ ≤ (2 * d) * (q + 1) := by
        change (2 * d) * q + g % (2 * d) = g at he
        rw [Nat.mul_add, mul_one]
        omega
      _ ≤ (2 * d) * (2 * q) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  exact hgap.trans (by exact_mod_cast hbound)

end Sandwich
