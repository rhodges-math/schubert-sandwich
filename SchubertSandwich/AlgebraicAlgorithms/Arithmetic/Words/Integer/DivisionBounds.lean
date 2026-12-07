
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.IntegerDivision
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Scale and bit bounds for signed geometric division -/

namespace PolynomialSystems

open Finset

/-- The leading nonzero divisor bit determines a power-of-two scale. -/
def geometricDivisionScale (divisor : ℤ) : ℕ :=
  divisor.natAbs.log2 + 1

/-- A positive divisor lies in the upper half of its scale interval. -/
theorem geometricDivisionScale_spec (divisor : ℤ) (hd : 0 < divisor) :
    (2 : ℝ) ^ geometricDivisionScale divisor / 2 ≤ divisor ∧
      (divisor : ℝ) < (2 : ℝ) ^ geometricDivisionScale divisor := by
  have hcast : (divisor.natAbs : ℤ) = divisor := Int.natAbs_of_nonneg hd.le
  have hn : divisor.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd.ne'
  have hlo : (2 : ℝ) ^ divisor.natAbs.log2 ≤ divisor.natAbs := by
    exact_mod_cast Nat.log2_self_le hn
  have hhi : (divisor.natAbs : ℝ) < (2 : ℝ) ^ (divisor.natAbs.log2 + 1) := by
    exact_mod_cast (Nat.lt_log2_self (n := divisor.natAbs))
  have hcast' : (divisor.natAbs : ℝ) = divisor := by
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using congrArg (Int.castRingHom ℝ) hcast
  rw [hcast'] at hlo hhi
  unfold geometricDivisionScale
  exact ⟨by rw [pow_succ, mul_div_cancel_right₀ _ (by norm_num)]; exact hlo, hhi⟩

/-- The scale is bounded by the given divisor width plus one. -/
theorem geometricDivisionScale_le (divisor : ℤ) (hd : 0 < divisor) (width : ℕ)
    (hwidth : divisor.natAbs ≤ 2 ^ width) :
    geometricDivisionScale divisor ≤ width + 1 := by
  unfold geometricDivisionScale
  apply Nat.succ_le_succ
  have hp := (Nat.log2_self_le (Int.natAbs_ne_zero.mpr hd.ne')).trans hwidth
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp

/-- The scaled numerator retains polynomial bit width before the right shift. -/
theorem geometricQuotientNumerator_abs_le (a b : ℤ) (scale terms width : ℕ)
    (hb : 0 ≤ b) (hcap : (b : ℝ) ≤ (2 : ℝ) ^ scale)
    (hwidth : |(a : ℝ)| ≤ (2 : ℝ) ^ width) :
    |(geometricQuotientNumerator a b scale terms : ℝ)| ≤
      (2 : ℝ) ^ (width + terms + scale * terms) := by
  let m := (2 : ℝ) ^ scale
  have hm : 1 ≤ m := one_le_pow₀ (by norm_num)
  have hbR : 0 ≤ (b : ℝ) := by exact_mod_cast hb
  have he : 0 ≤ m - (b : ℝ) := sub_nonneg.mpr hcap
  have hterm (i : ℕ) (hi : i ∈ range terms) :
      |(m - (b : ℝ)) ^ i * m ^ (terms - 1 - i)| ≤ m ^ terms := by
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg he _) (pow_nonneg (zero_le_one.trans hm) _))]
    calc
      _ ≤ m ^ i * m ^ (terms - 1 - i) := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ he (sub_le_self _ hbR) _) (pow_nonneg (zero_le_one.trans hm) _)
      _ ≤ _ := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hm (by have h := Finset.mem_range.mp hi; omega)
  unfold geometricQuotientNumerator
  push_cast
  change |(a : ℝ) * ∑ i ∈ range terms, (m - (b : ℝ)) ^ i * m ^ (terms - 1 - i)| ≤ _
  rw [abs_mul]
  have hsum : |∑ i ∈ range terms, (m - (b : ℝ)) ^ i * m ^ (terms - 1 - i)| ≤
      (terms : ℝ) * m ^ terms := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ range terms, m ^ terms := Finset.sum_le_sum hterm
      _ = _ := by simp
  have hterms : (terms : ℝ) ≤ (2 : ℝ) ^ terms := by
    exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n := terms)))
  calc
    _ ≤ (2 : ℝ) ^ width * ((terms : ℝ) * m ^ terms) :=
      mul_le_mul hwidth hsum (abs_nonneg _) (by positivity)
    _ ≤ (2 : ℝ) ^ width * ((2 : ℝ) ^ terms * m ^ terms) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hterms (pow_nonneg
        (zero_le_one.trans hm) _))
        (by positivity)
    _ = _ := by dsimp [m]; rw [← pow_mul, pow_add, pow_add]; ring

end PolynomialSystems
