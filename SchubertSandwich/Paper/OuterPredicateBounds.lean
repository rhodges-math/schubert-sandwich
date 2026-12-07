import SchubertSandwich.Paper.ParameterBounds

/-! # Bounds for the common predicate numerators

The exact source precision makes every scalar numerator at most the common
denominator.
-/

namespace Sandwich

private theorem coverBound_le_half_mesh_power (n s : ℕ) :
    coverBound n ≤ 2 ^ (sourcePrecision n s - 1) := by
  by_cases hn : n = 0
  · subst n
    change 0 ≤ 2 ^ (sourcePrecision 0 s - 1)
    exact Nat.zero_le _
  · have hd := coordinateDimension_pos (Nat.pos_of_ne_zero hn)
    have hp := sourcePrecision_ge_five n s
    have hm := (sourcePrecision_admissible n s).2.2.1
    have hdouble : 2 * coverBound n ≤ 1000 * coordinateDimension n * (coverBound n + 1) :=
      (Nat.mul_le_mul_left 2 (Nat.le_succ _)).trans
        (Nat.mul_le_mul_right _ (by omega))
    have hpow : 2 ^ sourcePrecision n s = 2 ^ (sourcePrecision n s - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ sourcePrecision n s)]
    rw [hpow] at hm
    omega

/-- The exact radius numerator is no larger than the shared denominator. -/
theorem predicateRadiusNum_le_denominator (n s : ℕ) :
    predicateRadiusNum n s ≤ predicateDenominator n s := by
  unfold predicateRadiusNum predicateDenominator
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The exact affine-error numerator is no larger than the radius numerator. -/
theorem predicateErrorNum_le_radius (n s : ℕ) :
    predicateErrorNum n s ≤ predicateRadiusNum n s := by
  have hN := sourcePrecision_ge_dimension n s
  have hT := sourcePrecision_le_targetPrecision n s
  unfold predicateErrorNum predicateRadiusNum
  calc
    _ ≤ 2 ^ (sourcePrecision n s - 1) *
        2 ^ (targetPrecision n s - sourcePrecision n s + 1) :=
      Nat.mul_le_mul_right _ (coverBound_le_half_mesh_power n s)
    _ = 2 ^ targetPrecision n s := by rw [← pow_add]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The exact Good budget numerator is bounded by the same common denominator. -/
theorem predicateGoodNum_le_denominator (n s : ℕ) :
    predicateGoodNum n s ≤ predicateDenominator n s := by
  have hN := sourcePrecision_ge_dimension n s
  have hK := coverBound_le_half_mesh_power n s
  have hfirst : 2 ^ (sourcePrecision n s + 3) ≤
      2 ^ (targetPrecision n s + sourcePrecision n s + 2) := by
    apply Nat.pow_le_pow_right (by norm_num)
    unfold targetPrecision
    omega
  have hlast : coverBound n * 2 ^ (targetPrecision n s + 3) ≤
      2 ^ (targetPrecision n s + sourcePrecision n s + 2) := by
    calc
      _ ≤ 2 ^ (sourcePrecision n s - 1) * 2 ^ (targetPrecision n s + 3) :=
        Nat.mul_le_mul_right _ hK
      _ = _ := by
        rw [← pow_add, show (sourcePrecision n s - 1) + (targetPrecision n s + 3) =
          targetPrecision n s + sourcePrecision n s + 2 by omega]
  unfold predicateGoodNum predicateDenominator
  calc
    _ ≤ 2 ^ (targetPrecision n s + sourcePrecision n s + 2) +
        2 ^ (targetPrecision n s + sourcePrecision n s + 2) := Nat.add_le_add hfirst hlast
    _ = _ := by
      rw [show targetPrecision n s + sourcePrecision n s + 3 =
        (targetPrecision n s + sourcePrecision n s + 2) + 1 by omega]
      conv_rhs => rw [pow_succ]
      omega

end Sandwich
