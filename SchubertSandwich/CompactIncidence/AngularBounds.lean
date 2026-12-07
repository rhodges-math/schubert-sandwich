import SchubertSandwich.CompactIncidence.IncidenceMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Derivatives of full-turn phases

The first two angular derivatives are scalar multiples of the phase. Their norms are
bounded uniformly on the whole real line, including across periodic seams.
-/

namespace CompactIncidence

/-- The first angular derivative of a full-turn phase. -/
noncomputable def unitPhaseDeriv (θ : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) * Complex.I * unitPhase θ

/-- The second angular derivative of a full-turn phase. -/
noncomputable def unitPhaseSecond (θ : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ) * Complex.I) ^ 2 * unitPhase θ

/-- Differentiating a full-turn phase multiplies it by `2πi`. -/
theorem hasDerivAt_unitPhase (θ : ℝ) : HasDerivAt unitPhase (unitPhaseDeriv θ) θ := by
  have hlinear : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) θ := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id θ).const_mul (2 * Real.pi)
  have hangle := hlinear.ofReal_comp.mul_const Complex.I
  unfold unitPhaseDeriv unitPhase
  simpa only [mul_comm] using hangle.cexp

/-- Differentiating the first angular derivative multiplies the phase by `(2πi)²`. -/
theorem hasDerivAt_unitPhaseDeriv (θ : ℝ) :
    HasDerivAt unitPhaseDeriv (unitPhaseSecond θ) θ := by
  unfold unitPhaseDeriv
  convert (hasDerivAt_unitPhase θ).const_mul
    (((2 * Real.pi : ℝ) : ℂ) * Complex.I) using 1
  simp only [unitPhaseDeriv, unitPhaseSecond, pow_two, mul_assoc]

/-- The first angular derivative is uniformly bounded by seven. -/
theorem norm_unitPhaseDeriv_le_seven (θ : ℝ) : ‖unitPhaseDeriv θ‖ ≤ 7 := by
  have hnorm : ‖unitPhaseDeriv θ‖ = 2 * Real.pi := by
    simp [unitPhaseDeriv, norm_unitPhase, abs_of_pos Real.pi_pos]
  rw [hnorm]
  linarith [Real.pi_lt_d2]

/-- The second angular derivative is uniformly bounded by forty. -/
theorem norm_unitPhaseSecond_le_forty (θ : ℝ) : ‖unitPhaseSecond θ‖ ≤ 40 := by
  have hnorm : ‖unitPhaseSecond θ‖ = (2 * Real.pi) ^ 2 := by
    simp [unitPhaseSecond, norm_pow, norm_unitPhase, abs_of_pos Real.pi_pos]
  rw [hnorm]
  have hpi := Real.pi_lt_d2
  nlinarith [Real.pi_pos]

end CompactIncidence
