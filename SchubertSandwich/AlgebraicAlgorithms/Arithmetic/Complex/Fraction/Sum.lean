import Mathlib.Data.Rat.Cast.Order
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A single denominator for a finite bank of exact rational terms -/

namespace PolynomialSystems

open Finset
open scoped BigOperators

/-- Clear all denominators in one parallel product. -/
def fractionSumDenominator {ι : Type*} [Fintype ι] (denominator : ι → ℕ) : ℕ :=
  ∏ i, denominator i

/-- Each summand is multiplied by the product of the other denominators. -/
def fractionSumNumerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (numerator : ι → ℤ) (denominator : ι → ℕ) : ℤ :=
  ∑ i, numerator i * ∏ j ∈ univ.erase i, (denominator j : ℤ)

/-- The numerator and denominator represent exactly the sum. -/
theorem fractionSum_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (numerator : ι → ℤ) (denominator : ι → ℕ) (hden : ∀ i, 0 < denominator i) :
    (fractionSumNumerator numerator denominator : ℚ) / fractionSumDenominator denominator =
      ∑ i, (numerator i : ℚ) / (denominator i : ℚ) := by
  let D := fractionSumDenominator denominator
  have hp : ∀ i, (denominator i : ℚ) ≠ 0 := fun i => by exact_mod_cast (hden i).ne'
  have hd : (D : ℚ) ≠ 0 := by
    unfold D fractionSumDenominator
    push_cast
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  apply (div_eq_iff hd).mpr
  rw [Finset.sum_mul]
  unfold fractionSumNumerator
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  change _ = (numerator i : ℚ) / (denominator i : ℚ) * (D : ℚ)
  have he : (D : ℚ) = (denominator i : ℚ) * ∏ j ∈ univ.erase i, (denominator j : ℚ) := by
    unfold D fractionSumDenominator
    push_cast
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  rw [he, ← mul_assoc, div_mul_cancel₀ _ (hp i)]

/-- A common polynomial bit-width envelope for the two integer words. -/
theorem fractionSum_magnitude {ι : Type*} [Fintype ι] [DecidableEq ι]
    (numerator : ι → ℤ) (denominator : ι → ℕ) (width : ℕ)
    (hnum : ∀ i, |(numerator i : ℝ)| ≤ (2 : ℝ) ^ width)
    (hden : ∀ i, (denominator i : ℝ) ≤ (2 : ℝ) ^ width) :
    let n := Fintype.card ι
    (fractionSumDenominator denominator : ℝ) ≤ (2 : ℝ) ^ (width * n) ∧
      |(fractionSumNumerator numerator denominator : ℝ)| ≤ (2 : ℝ) ^ (n + width * (n + 1)) := by
  let n := Fintype.card ι
  have hprod (s : Finset ι) : (∏ j ∈ s, (denominator j : ℝ)) ≤ (2 : ℝ) ^ (width * n) := by
    rw [pow_mul]
    calc
      _ ≤ ∏ _ ∈ s, (2 : ℝ) ^ width :=
        Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg (denominator j)) (fun j _ => hden j)
      _ = ((2 : ℝ) ^ width) ^ s.card := by simp
      _ ≤ _ := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Finset.card_le_univ _)
  constructor
  · unfold fractionSumDenominator
    push_cast
    exact hprod univ
  · unfold fractionSumNumerator
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm (i : ι) : |(numerator i : ℝ) * ∏ j ∈ univ.erase i, (denominator j : ℝ)| ≤
        (2 : ℝ) ^ (width * (n + 1)) := by
      have hp : 0 ≤ ∏ j ∈ univ.erase i, (denominator j : ℝ) :=
        Finset.prod_nonneg (fun j _ => Nat.cast_nonneg (denominator j))
      rw [abs_mul, abs_of_nonneg hp]
      have h := mul_le_mul (hnum i) (hprod (univ.erase i)) hp
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) width)
      rw [← pow_add] at h
      convert h using 1
      congr 1
      ring
    calc
      _ ≤ ∑ _ : ι, (2 : ℝ) ^ (width * (n + 1)) := Finset.sum_le_sum fun j _ => hterm j
      _ = (n : ℝ) * (2 : ℝ) ^ (width * (n + 1)) := by simp [n]
      _ ≤ _ := by
        rw [pow_add]
        have h : (n : ℝ) ≤ (2 : ℝ) ^ n := by
          exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
        exact mul_le_mul_of_nonneg_right h (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)

end PolynomialSystems
