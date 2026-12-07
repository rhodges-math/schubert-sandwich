import SchubertSandwich.Paper.SourceGridGeometry
import SchubertSandwich.LinearProgramming.Words.Basic

/-! # Evaluator error and source-center guards

The extra evaluation bits absorb derivative row sums and the trace marker.
Source-center numerators and denominators are the dyadic grid data.
-/

namespace Sandwich

/-- Rescaling the evaluator coefficients reaches the common denominator of the exact cube error. -/
theorem evaluation_rescale_exponent (n s : ℕ) :
    evaluationPrecision n s + 2 + (sourcePrecision n s - coordinateDimension n - 3) =
      targetPrecision n s + sourcePrecision n s + 3 := by
  have hN := sourcePrecision_ge_dimension n s
  unfold evaluationPrecision cubeEvaluationPrecision targetPrecision
  omega

/-- The scalar guard can be shared between norm conversion and the requested precision. -/
theorem cubeEvaluation_scaled_error_le (n p c a : ℕ)
    (hc : c * 2 ^ a ≤ 2 ^ (coordinateDimension n + 4)) :
    (c : ℝ) * ((2 : ℝ) ^ cubeEvaluationPrecision n p)⁻¹ ≤
      ((2 : ℝ) ^ (3 * p + a))⁻¹ := by
  rw [← div_eq_mul_inv, ← one_div ((2 : ℝ) ^ (3 * p + a)),
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, cubeEvaluationPrecision,
    Nat.add_assoc]
  simp only [pow_add]
  rw [← pow_add ((2 : ℝ)) (coordinateDimension n) 4]
  calc
    _ = (2 : ℝ) ^ (3 * p) * ((c : ℝ) * (2 : ℝ) ^ a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)

/-- One scalar evaluation error is at most the target error. -/
theorem cubeEvaluation_error_le_target (n p : ℕ) :
    ((2 : ℝ) ^ cubeEvaluationPrecision n p)⁻¹ ≤ ((2 : ℝ) ^ (3 * p))⁻¹ := by
  simpa only [Nat.cast_one, one_mul, Nat.add_zero] using
    cubeEvaluation_scaled_error_le n p 1 0 (by simpa using Nat.one_le_two_pow)

/-- Summing one evaluation error per source coordinate fits the target error. -/
theorem cubeEvaluation_dimension_error_le (n p : ℕ) :
    (coordinateDimension n : ℝ) * ((2 : ℝ) ^ cubeEvaluationPrecision n p)⁻¹ ≤
      ((2 : ℝ) ^ (3 * p))⁻¹ := by
  have hd := (coordinateDimension_le_two_pow n).trans
    (Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) (Nat.le_add_right _ 4))
  simpa only [Nat.add_zero] using
    cubeEvaluation_scaled_error_le n p (coordinateDimension n) 0 (by simpa using hd)

/-- The source-center evaluation precision absorbs the Euclidean-to-sup norm conversion. -/
theorem evaluation_error_le_target_div_sqrt {n : ℕ} (hn : 2 ≤ n) (s : ℕ) :
    ((2 : ℝ) ^ evaluationPrecision n s)⁻¹ ≤
      (targetMesh n s : ℝ) / Real.sqrt (coordinateDimension n : ℝ) := by
  have hnzero : 0 < n := by omega
  have hd : (0 : ℝ) < (coordinateDimension n : ℝ) := by
    unfold coordinateDimension
    positivity
  have hd₁ : (1 : ℝ) ≤ (coordinateDimension n : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.cast_pos.mp hd))
  have hr : Real.sqrt (coordinateDimension n : ℝ) ≤ (coordinateDimension n : ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hd.le).mp
    rw [Real.sq_sqrt hd.le, pow_two]
    exact le_mul_of_one_le_right hd.le hd₁
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hd), mul_comm]
  apply (mul_le_mul_of_nonneg_right hr (by positivity)).trans
  simpa only [evaluationPrecision, targetMesh_cast, targetPrecision] using
    cubeEvaluation_dimension_error_le n (sourcePrecision n s)

/-- The four rank-sized trace error sums fit the target error. -/
theorem cubeEvaluation_marker_error_le (n p : ℕ) :
    4 * (n : ℝ) * ((2 : ℝ) ^ cubeEvaluationPrecision n p)⁻¹ ≤
      ((2 : ℝ) ^ (3 * p))⁻¹ := by
  have hn : n ≤ coordinateDimension n := by
    have hself := Nat.le_mul_self n
    unfold coordinateDimension
    omega
  have hbudget : 4 * n ≤ 2 ^ (coordinateDimension n + 4) := by
    calc
      4 * n ≤ 4 * 2 ^ coordinateDimension n :=
        Nat.mul_le_mul_left 4 (hn.trans (coordinateDimension_le_two_pow n))
      _ ≤ _ := by rw [pow_add]; norm_num; omega
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.add_zero] using
    cubeEvaluation_scaled_error_le n p (4 * n) 0 (by simpa using hbudget)


end Sandwich
