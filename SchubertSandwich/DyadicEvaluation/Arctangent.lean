import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rational approximations to the arctangent and pi

Finite rational arctangent sums give approximations to pi by Machin's formula.
The error is bounded by a geometric tail whose rate is independent of the truncation length.

## Main definitions

* `arctanApprox`: the finite rational Taylor sum at a rational argument.
* `piApprox`: the Machin combination of two finite rational Taylor sums.

## Main results

* `arctanApprox_error`: the geometric truncation bound on the half-unit interval.
* `piApprox_error`: a geometric error bound for the rational approximation to pi.
-/

namespace DyadicEvaluation

open Finset

/-- The first `m` terms of the arctangent power series, evaluated in the rationals. -/
def arctanApprox (q : ℚ) (m : ℕ) : ℚ :=
  ∑ i ∈ range m, (-1) ^ i * q ^ (2 * i + 1) / (2 * i + 1)

/-- Casting a finite rational arctangent sum gives the corresponding real sum. -/
theorem arctanApprox_cast (q : ℚ) (m : ℕ) :
    (arctanApprox q m : ℝ) =
      ∑ i ∈ range m, (-1) ^ i * (q : ℝ) ^ (2 * i + 1) / (2 * i + 1) := by
  simp only [arctanApprox, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat]

/-- Arctangent series terms on the half-unit interval admit a geometric majorant. -/
theorem arctan_term_bound {x : ℝ} (hx : |x| ≤ 1 / 2) (i : ℕ) :
    ‖(-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1)‖ ≤ (1 / 4 : ℝ) ^ i := by
  have hden : (1 : ℝ) ≤ 2 * i + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hpow : |x| ^ 2 ≤ (1 / 4 : ℝ) := by
    nlinarith [abs_nonneg x]
  calc
    ‖(-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1)‖ =
        |x| ^ (2 * i + 1) / (2 * i + 1) := by
      simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * i + 1)]
    _ ≤ |x| ^ (2 * i + 1) := div_le_self (by positivity) hden
    _ = (|x| ^ 2) ^ i * |x| := by rw [pow_succ, pow_mul]
    _ ≤ (1 / 4 : ℝ) ^ i * 1 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hpow i) (hx.trans (by norm_num))
        (abs_nonneg x) (by positivity)
    _ = (1 / 4 : ℝ) ^ i := mul_one _

/-- The rational arctangent approximation has a geometric truncation error. -/
theorem arctanApprox_error (q : ℚ) (hq : |(q : ℝ)| ≤ 1 / 2) (m : ℕ) :
    |(arctanApprox q m : ℝ) - Real.arctan q| ≤
      (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ m := by
  have hseries := Real.hasSum_arctan (x := (q : ℝ)) (by
    rw [Real.norm_eq_abs]
    exact hq.trans_lt (by norm_num))
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hseries
  have h := norm_sub_le_of_geometric_bound_of_hasSum (r := (1 / 4 : ℝ)) (C := 1)
    (by norm_num) (fun i => by simpa only [one_mul] using arctan_term_bound hq i)
    hseries m
  rw [← arctanApprox_cast, Real.norm_eq_abs] at h
  convert h using 1; ring

/-- The Machin combination of rational arctangent sums. -/
def piApprox (m : ℕ) : ℚ :=
  16 * arctanApprox (1 / 5) m - 4 * arctanApprox (1 / 239) m

/-- The rational Machin approximation has an error decreasing geometrically with its length. -/
theorem piApprox_error (m : ℕ) :
    |(piApprox m : ℝ) - Real.pi| ≤ (80 / 3 : ℝ) * (1 / 4 : ℝ) ^ m := by
  have hfive := arctanApprox_error (1 / 5) (by norm_num) m
  have htwo := arctanApprox_error (1 / 239) (by norm_num) m
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hfive htwo
  have hmachin := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have hpi : Real.pi =
      16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
    norm_num only [one_div] at ⊢
    linarith
  have hexpand : (piApprox m : ℝ) - Real.pi =
      16 * ((arctanApprox (1 / 5) m : ℝ) - Real.arctan (1 / 5)) -
        4 * ((arctanApprox (1 / 239) m : ℝ) - Real.arctan (1 / 239)) := by
    rw [hpi]
    push_cast [piApprox]
    ring
  rw [hexpand]
  calc
    _ ≤ |16 * ((arctanApprox (1 / 5) m : ℝ) - Real.arctan (1 / 5))| +
        |4 * ((arctanApprox (1 / 239) m : ℝ) - Real.arctan (1 / 239))| :=
      abs_sub _ _
    _ = 16 * |(arctanApprox (1 / 5) m : ℝ) - Real.arctan (1 / 5)| +
        4 * |(arctanApprox (1 / 239) m : ℝ) - Real.arctan (1 / 239)| := by
      norm_num [abs_mul]
    _ ≤ 16 * ((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ m) +
        4 * ((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ m) := by
      gcongr
    _ = (80 / 3 : ℝ) * (1 / 4 : ℝ) ^ m := by ring

/-- A rational approximation to pi with a number of terms linear in the requested precision. -/
def piDyadicApprox (a : ℕ) : ℚ := piApprox (a + 5)

/-- The error of the precision-indexed pi approximation is at most `2` to minus the precision. -/
theorem piDyadicApprox_error (a : ℕ) :
    |(piDyadicApprox a : ℝ) - Real.pi| ≤ (1 / 2 : ℝ) ^ a := by
  refine (piApprox_error (a + 5)).trans ?_
  calc
    (80 / 3 : ℝ) * (1 / 4 : ℝ) ^ (a + 5) =
        ((80 / 3 : ℝ) * (1 / 4 : ℝ) ^ 5) * (1 / 4 : ℝ) ^ a := by
      rw [pow_add]
      ring
    _ ≤ 1 * (1 / 2 : ℝ) ^ a :=
      mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) a)
        (by positivity) (by norm_num)
    _ = (1 / 2 : ℝ) ^ a := one_mul _

end DyadicEvaluation
