import SchubertSandwich.CompactIncidence.PolarDerivatives
import Mathlib.Tactic.Linarith

/-! # Uniform squared norms of polar derivatives

The radial bounds and the full-turn phase bounds control all first and second
coordinate derivatives uniformly, with room for the Euclidean operator-norm estimates.
-/

namespace CompactIncidence

open RationalRotations
open scoped Matrix.Norms.Frobenius

private theorem square_le_of_abs_le {x c : ℝ} (hc : 0 ≤ c) (h : |x| ≤ c) : x ^ 2 ≤ c ^ 2 := by
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg x) hc).mpr h

/-- The squared radial first-derivative norm is at most sixty-four. -/
theorem norm_sq_polarRadialDeriv_le (r θ : ℝ) : ‖polarRadialDeriv r θ‖ ^ 2 ≤ 64 := by
  have ha := square_le_of_abs_le (by norm_num) (abs_radialADeriv_le_four r)
  have hu := square_le_of_abs_le (by norm_num) (abs_radialUDeriv_le_four r)
  rw [polarRadialDeriv, frobenius_norm_sq_phaseMatrix, norm_unitPhase]
  nlinarith

/-- The squared angular first-derivative norm is at most ninety-eight. -/
theorem norm_sq_polarAngularDeriv_le (r θ : ℝ) : ‖polarAngularDeriv r θ‖ ^ 2 ≤ 98 := by
  have hu := square_le_of_abs_le (by norm_num) (abs_radialU_le_one r)
  have hphase := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 7)).mpr
    (norm_unitPhaseDeriv_le_seven θ)
  have hproduct := mul_le_mul hu hphase (sq_nonneg ‖unitPhaseDeriv θ‖)
    (by norm_num : (0 : ℝ) ≤ 1 ^ 2)
  rw [polarAngularDeriv, frobenius_norm_sq_phaseMatrix]
  nlinarith

/-- The squared radial second-derivative norm is at most one thousand twenty-four. -/
theorem norm_sq_polarRadialSecond_le (r θ : ℝ) : ‖polarRadialSecond r θ‖ ^ 2 ≤ 1024 := by
  have ha := square_le_of_abs_le (by norm_num) (abs_radialASecond_le_sixteen r)
  have hu := square_le_of_abs_le (by norm_num) (abs_radialUSecond_le_sixteen r)
  rw [polarRadialSecond, frobenius_norm_sq_phaseMatrix, norm_unitPhase]
  nlinarith

/-- The squared angular second-derivative norm is at most three thousand two hundred. -/
theorem norm_sq_polarAngularSecond_le (r θ : ℝ) : ‖polarAngularSecond r θ‖ ^ 2 ≤ 3200 := by
  have hu := square_le_of_abs_le (by norm_num) (abs_radialU_le_one r)
  have hphase := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 40)).mpr
    (norm_unitPhaseSecond_le_forty θ)
  have hproduct := mul_le_mul hu hphase (sq_nonneg ‖unitPhaseSecond θ‖)
    (by norm_num : (0 : ℝ) ≤ 1 ^ 2)
  rw [polarAngularSecond, frobenius_norm_sq_phaseMatrix]
  nlinarith

/-- The squared mixed-derivative norm is at most one thousand five hundred sixty-eight. -/
theorem norm_sq_polarMixedDeriv_le (r θ : ℝ) : ‖polarMixedDeriv r θ‖ ^ 2 ≤ 1568 := by
  have hu := square_le_of_abs_le (by norm_num) (abs_radialUDeriv_le_four r)
  have hphase := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 7)).mpr
    (norm_unitPhaseDeriv_le_seven θ)
  have hproduct := mul_le_mul hu hphase (sq_nonneg ‖unitPhaseDeriv θ‖)
    (by norm_num : (0 : ℝ) ≤ 4 ^ 2)
  rw [polarMixedDeriv, frobenius_norm_sq_phaseMatrix]
  nlinarith

end CompactIncidence
