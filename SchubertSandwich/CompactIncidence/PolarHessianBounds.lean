import SchubertSandwich.CompactIncidence.PolarHessian
import SchubertSandwich.CompactIncidence.CoordinateNorms

/-! # The Euclidean polar Hessian bound

The four Hessian entries have squared norms whose sum is below ten thousand.
Cauchy--Schwarz then bounds the full second differential by one hundred.
-/

namespace CompactIncidence

open scoped Matrix.Norms.Frobenius

/-- The second Euclidean derivative of a polar rotation has Frobenius bound one hundred. -/
theorem norm_fderiv_fderiv_polarMap_apply_le (p v w : ℝ × ℝ) :
    ‖fderiv ℝ (fun q => fderiv ℝ polarMap q v) p w‖ ≤
      100 * Real.sqrt (v.1 ^ 2 + v.2 ^ 2) * Real.sqrt (w.1 ^ 2 + w.2 ^ 2) := by
  let c : Fin 4 → ℝ := ![v.1 * w.1, v.1 * w.2, v.2 * w.1, v.2 * w.2]
  let M : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![polarRadialSecond p.1 p.2, polarMixedDeriv p.1 p.2,
      polarMixedDeriv p.1 p.2, polarAngularSecond p.1 p.2]
  have hexpand : fderiv ℝ (fun q => fderiv ℝ polarMap q v) p w = ∑ i, c i • M i := by
    rw [fderiv_fderiv_polarMap_apply]
    simp [c, M, Fin.sum_univ_four, smul_add, smul_smul, add_assoc]
  have hc : (∑ i, c i ^ 2) = (v.1 ^ 2 + v.2 ^ 2) * (w.1 ^ 2 + w.2 ^ 2) := by
    simp [c, Fin.sum_univ_four, mul_pow]
    ring
  have hM : (∑ i, ‖M i‖ ^ 2) ≤ 100 ^ 2 := by
    have hr := norm_sq_polarRadialSecond_le p.1 p.2
    have hm := norm_sq_polarMixedDeriv_le p.1 p.2
    have ht := norm_sq_polarAngularSecond_le p.1 p.2
    simpa [M, Fin.sum_univ_four] using (show
      ‖polarRadialSecond p.1 p.2‖ ^ 2 + ‖polarMixedDeriv p.1 p.2‖ ^ 2 +
        ‖polarMixedDeriv p.1 p.2‖ ^ 2 + ‖polarAngularSecond p.1 p.2‖ ^ 2 ≤ 100 ^ 2 by
      linarith)
  have hroot : Real.sqrt (∑ i, ‖M i‖ ^ 2) ≤ 100 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, hM⟩
  rw [hexpand]
  calc
    ‖∑ i, c i • M i‖ ≤ Real.sqrt (∑ i, c i ^ 2) * Real.sqrt (∑ i, ‖M i‖ ^ 2) :=
      norm_sum_smul_le_sqrt c M
    _ ≤ Real.sqrt (∑ i, c i ^ 2) * 100 :=
      mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)
    _ = 100 * Real.sqrt (v.1 ^ 2 + v.2 ^ 2) * Real.sqrt (w.1 ^ 2 + w.2 ^ 2) := by
      rw [hc, Real.sqrt_mul (add_nonneg (sq_nonneg v.1) (sq_nonneg v.2))]
      ring

end CompactIncidence
