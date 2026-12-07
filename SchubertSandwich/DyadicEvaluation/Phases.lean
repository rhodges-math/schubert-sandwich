import SchubertSandwich.DyadicEvaluation.Arctangent
import SchubertSandwich.DyadicEvaluation.AngleDoubling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rational approximations to unit-circle phases

Combining the rational pi approximation with bounded-angle trigonometric evaluation approximates
the sine and cosine of a full turn times a rational phase. The precision allowance accounts for
both errors by the Lipschitz bounds for sine and cosine.
-/

namespace DyadicEvaluation

/-- A rational approximation to the sine and cosine of a full turn times a rational phase. -/
def phaseApprox (θ : ℚ) (a : ℕ) : ℚ × ℚ :=
  trigApprox (2 * piDyadicApprox (a + 3) * θ) (a + 2)

/-- The phase evaluator uses a pi approximation and two additional trigonometric precision bits. -/
theorem phaseApprox_eq (θ : ℚ) (a : ℕ) :
    phaseApprox θ a = trigApprox (2 * piDyadicApprox (a + 3) * θ) (a + 2) := rfl

/-- The pi approximation used for phases has absolute value at most four. -/
theorem abs_piDyadicApprox_le_four (a : ℕ) : |(piDyadicApprox (a + 3) : ℝ)| ≤ 4 := by
  have herror := piDyadicApprox_error (a + 3)
  have hpow : (1 / 2 : ℝ) ^ (a + 3) ≤ 1 / 8 := by
    rw [pow_add]
    have h := pow_le_one₀ (a := (1 / 2 : ℝ)) (n := a) (by norm_num) (by norm_num)
    norm_num
    linarith
  calc
    |(piDyadicApprox (a + 3) : ℝ)| =
        |((piDyadicApprox (a + 3) : ℝ) - Real.pi) + Real.pi| := by congr 1; ring
    _ ≤ |(piDyadicApprox (a + 3) : ℝ) - Real.pi| + |Real.pi| := abs_add_le _ _
    _ ≤ 4 := by
      rw [abs_of_pos Real.pi_pos]
      linarith [Real.pi_lt_d2]

/-- The rational angle evaluated by the trigonometric routine stays in its bounded interval. -/
theorem phase_angle_bound (θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1) (a : ℕ) :
    |((2 * piDyadicApprox (a + 3) * θ : ℚ) : ℝ)| ≤ 8 := by
  push_cast
  rw [abs_mul, abs_mul]
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [abs_piDyadicApprox_le_four a, abs_nonneg (θ : ℝ),
    abs_nonneg (piDyadicApprox (a + 3) : ℝ)]

/-- Replacing pi by its rational approximation perturbs a full-turn angle by at most twice
the pi error for phases of absolute value at most one. -/
theorem phase_angle_error (θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1) (a : ℕ) :
    |((2 * piDyadicApprox (a + 3) * θ : ℚ) : ℝ) - 2 * Real.pi * θ| ≤
      2 * (1 / 2 : ℝ) ^ (a + 3) := by
  have hrewrite :
      ((2 * piDyadicApprox (a + 3) * θ : ℚ) : ℝ) - 2 * Real.pi * θ =
      2 * ((piDyadicApprox (a + 3) : ℝ) - Real.pi) * θ := by
    push_cast
    ring
  rw [hrewrite, abs_mul, abs_mul]
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := mul_le_mul (piDyadicApprox_error (a + 3)) hθ
    (abs_nonneg (θ : ℝ)) (by positivity)
  nlinarith

/-- Sine and cosine of full-turn rational phases have rational approximations
at binary precision. -/
theorem phaseApprox_error (θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1) (a : ℕ) :
    |((phaseApprox θ a).1 : ℝ) - Real.sin (2 * Real.pi * θ)| ≤ (1 / 2 : ℝ) ^ a ∧
      |((phaseApprox θ a).2 : ℝ) - Real.cos (2 * Real.pi * θ)| ≤ (1 / 2 : ℝ) ^ a := by
  have htrig := trigApprox_error (2 * piDyadicApprox (a + 3) * θ)
    (phase_angle_bound θ hθ a) (a + 2)
  rw [← phaseApprox_eq] at htrig
  have hangle := phase_angle_error θ hθ a
  have hbudget : (1 / 2 : ℝ) ^ (a + 2) + 2 * (1 / 2 : ℝ) ^ (a + 3) ≤
      (1 / 2 : ℝ) ^ a := by
    rw [pow_add, pow_add]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) a]
  constructor
  · have hsin := (Real.abs_sin_sub_sin_le
      (((2 * piDyadicApprox (a + 3) * θ : ℚ) : ℝ)) (2 * Real.pi * θ)).trans hangle
    calc
      _ ≤ |((phaseApprox θ a).1 : ℝ) -
          Real.sin (((2 * piDyadicApprox (a + 3) * θ : ℚ) : ℝ))| +
          |Real.sin (((2 * piDyadicApprox (a + 3) * θ : ℚ) : ℝ)) -
            Real.sin (2 * Real.pi * θ)| := abs_sub_le _ _ _
      _ ≤ _ := (add_le_add htrig.1 hsin).trans hbudget
  · have hcos := (Real.abs_cos_sub_cos_le
      (((2 * piDyadicApprox (a + 3) * θ : ℚ) : ℝ)) (2 * Real.pi * θ)).trans hangle
    calc
      _ ≤ |((phaseApprox θ a).2 : ℝ) -
          Real.cos (((2 * piDyadicApprox (a + 3) * θ : ℚ) : ℝ))| +
          |Real.cos (((2 * piDyadicApprox (a + 3) * θ : ℚ) : ℝ)) -
            Real.cos (2 * Real.pi * θ)| := abs_sub_le _ _ _
      _ ≤ _ := (add_le_add htrig.2 hcos).trans hbudget

end DyadicEvaluation
