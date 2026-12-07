import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rational sine and cosine sums

Finite Taylor sums at rational arguments approximate sine and cosine. On the half-unit interval,
a common geometric majorant bounds the truncation error for both sums.
-/

namespace DyadicEvaluation

open Finset

/-- The first `m` terms of the sine power series, evaluated in the rationals. -/
def sinApprox (q : ℚ) (m : ℕ) : ℚ :=
  ∑ i ∈ range m, (-1) ^ i * q ^ (2 * i + 1) / (Nat.factorial (2 * i + 1))

/-- The first `m` terms of the cosine power series, evaluated in the rationals. -/
def cosApprox (q : ℚ) (m : ℕ) : ℚ :=
  ∑ i ∈ range m, (-1) ^ i * q ^ (2 * i) / (Nat.factorial (2 * i))

/-- Casting the rational sine sum gives the corresponding finite real Taylor sum. -/
theorem sinApprox_cast (q : ℚ) (m : ℕ) :
    (sinApprox q m : ℝ) =
      ∑ i ∈ range m, (-1) ^ i * (q : ℝ) ^ (2 * i + 1) / (Nat.factorial (2 * i + 1)) := by
  simp only [sinApprox, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]

/-- Casting the rational cosine sum gives the corresponding finite real Taylor sum. -/
theorem cosApprox_cast (q : ℚ) (m : ℕ) :
    (cosApprox q m : ℝ) =
      ∑ i ∈ range m, (-1) ^ i * (q : ℝ) ^ (2 * i) / (Nat.factorial (2 * i)) := by
  simp only [cosApprox, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]

/-- Sine Taylor terms on the half-unit interval admit a geometric majorant. -/
theorem sin_term_bound {x : ℝ} (hx : |x| ≤ 1 / 2) (i : ℕ) :
    ‖(-1 : ℝ) ^ i * x ^ (2 * i + 1) / (Nat.factorial (2 * i + 1))‖ ≤
      (1 / 4 : ℝ) ^ i := by
  have hden : (1 : ℝ) ≤ Nat.factorial (2 * i + 1) := by
    exact_mod_cast Nat.factorial_pos (2 * i + 1)
  have hpow : |x| ^ 2 ≤ (1 / 4 : ℝ) := by
    nlinarith [abs_nonneg x]
  calc
    ‖(-1 : ℝ) ^ i * x ^ (2 * i + 1) / (Nat.factorial (2 * i + 1))‖ =
        |x| ^ (2 * i + 1) / (Nat.factorial (2 * i + 1)) := by
      simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_eq_abs, abs_of_nonneg
          (by positivity : (0 : ℝ) ≤ Nat.factorial (2 * i + 1))]
    _ ≤ |x| ^ (2 * i + 1) := div_le_self (by positivity) hden
    _ = (|x| ^ 2) ^ i * |x| := by rw [pow_succ, pow_mul]
    _ ≤ (1 / 4 : ℝ) ^ i * 1 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hpow i) (hx.trans (by norm_num))
        (abs_nonneg x) (by positivity)
    _ = (1 / 4 : ℝ) ^ i := mul_one _

/-- Cosine Taylor terms on the half-unit interval admit the same geometric majorant. -/
theorem cos_term_bound {x : ℝ} (hx : |x| ≤ 1 / 2) (i : ℕ) :
    ‖(-1 : ℝ) ^ i * x ^ (2 * i) / (Nat.factorial (2 * i))‖ ≤
      (1 / 4 : ℝ) ^ i := by
  have hden : (1 : ℝ) ≤ Nat.factorial (2 * i) := by
    exact_mod_cast Nat.factorial_pos (2 * i)
  have hpow : |x| ^ 2 ≤ (1 / 4 : ℝ) := by
    nlinarith [abs_nonneg x]
  calc
    ‖(-1 : ℝ) ^ i * x ^ (2 * i) / (Nat.factorial (2 * i))‖ =
        |x| ^ (2 * i) / (Nat.factorial (2 * i)) := by
      simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_eq_abs, abs_of_nonneg
          (by positivity : (0 : ℝ) ≤ Nat.factorial (2 * i))]
    _ ≤ |x| ^ (2 * i) := div_le_self (by positivity) hden
    _ = (|x| ^ 2) ^ i := by rw [pow_mul]
    _ ≤ (1 / 4 : ℝ) ^ i := pow_le_pow_left₀ (by positivity) hpow i

/-- The rational sine Taylor sum has a geometric truncation error. -/
theorem sinApprox_error (q : ℚ) (hq : |(q : ℝ)| ≤ 1 / 2) (m : ℕ) :
    |(sinApprox q m : ℝ) - Real.sin q| ≤ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ m := by
  have h := norm_sub_le_of_geometric_bound_of_hasSum (r := (1 / 4 : ℝ)) (C := 1)
    (by norm_num) (fun i => by simpa only [one_mul] using sin_term_bound hq i)
    (Real.hasSum_sin (q : ℝ)) m
  rw [← sinApprox_cast, Real.norm_eq_abs] at h
  convert h using 1; ring

/-- The rational cosine Taylor sum has a geometric truncation error. -/
theorem cosApprox_error (q : ℚ) (hq : |(q : ℝ)| ≤ 1 / 2) (m : ℕ) :
    |(cosApprox q m : ℝ) - Real.cos q| ≤ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ m := by
  have h := norm_sub_le_of_geometric_bound_of_hasSum (r := (1 / 4 : ℝ)) (C := 1)
    (by norm_num) (fun i => by simpa only [one_mul] using cos_term_bound hq i)
    (Real.hasSum_cos (q : ℝ)) m
  rw [← cosApprox_cast, Real.norm_eq_abs] at h
  convert h using 1; ring

end DyadicEvaluation
