import SchubertSandwich.CompactIncidence.PolarBounds
import SchubertSandwich.CompactIncidence.RotationSmoothness
import SchubertSandwich.CompactIncidence.ProductDerivative

/-! # The Fréchet derivative of a polar rotation

The two radial/angular derivatives give the action of the full derivative on a real
coordinate plane. The matrix codomain carries its Frobenius norm.
-/

namespace CompactIncidence

open RationalRotations
open scoped Matrix.Norms.Frobenius

/-- The polar rotation as a map on its real radial-angular coordinate plane. -/
noncomputable def polarMap (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  polarRotation p.1 p.2

/-- The polar map is smooth on its entire real coordinate plane. -/
theorem contDiff_polarMap (k : WithTop ℕ∞) : ContDiff ℝ k polarMap := by
  have hr : ContDiff ℝ k (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hθ : ContDiff ℝ k (fun p : ℝ × ℝ => unitPhase p.2) :=
    (contDiff_unitPhase k).comp contDiff_snd
  exact (contDiff_rotationBlock k).comp (hr.mul hθ)

/-- The full polar derivative acts by its radial and angular matrix derivatives. -/
theorem fderiv_polarMap_apply (p v : ℝ × ℝ) :
    fderiv ℝ polarMap p v = v.1 • polarRadialDeriv p.1 p.2 +
      v.2 • polarAngularDeriv p.1 p.2 := by
  exact fderiv_prod_apply_of_partials ((contDiff_polarMap 1).differentiable (by norm_num) p)
    (hasDerivAt_polarRotation_radial p.1 p.2) (hasDerivAt_polarRotation_angular p.1 p.2) v

/-- The first Euclidean derivative of a polar rotation has Frobenius bound twenty. -/
theorem norm_fderiv_polarMap_apply_le (p v : ℝ × ℝ) :
    ‖fderiv ℝ polarMap p v‖ ≤ 20 * Real.sqrt (v.1 ^ 2 + v.2 ^ 2) := by
  let A := polarRadialDeriv p.1 p.2
  let B := polarAngularDeriv p.1 p.2
  have hsum : ‖A‖ ^ 2 + ‖B‖ ^ 2 ≤ 20 ^ 2 := by
    have ha := norm_sq_polarRadialDeriv_le p.1 p.2
    have hb := norm_sq_polarAngularDeriv_le p.1 p.2
    change ‖A‖ ^ 2 ≤ 64 at ha
    change ‖B‖ ^ 2 ≤ 98 at hb
    linarith
  have hroot : Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2) ≤ 20 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, hsum⟩
  have hcauchy : |v.1| * ‖A‖ + |v.2| * ‖B‖ ≤
      Real.sqrt (v.1 ^ 2 + v.2 ^ 2) * Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
    simpa [Fin.sum_univ_two, sq_abs] using
      Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 2))
        ![|v.1|, |v.2|] ![‖A‖, ‖B‖]
  rw [fderiv_polarMap_apply]
  change ‖v.1 • A + v.2 • B‖ ≤ _
  calc
    ‖v.1 • A + v.2 • B‖ ≤ ‖v.1 • A‖ + ‖v.2 • B‖ := norm_add_le _ _
    _ = |v.1| * ‖A‖ + |v.2| * ‖B‖ := by rw [norm_smul, norm_smul]; rfl
    _ ≤ Real.sqrt (v.1 ^ 2 + v.2 ^ 2) * Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2) := hcauchy
    _ ≤ Real.sqrt (v.1 ^ 2 + v.2 ^ 2) * 20 :=
      mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)
    _ = 20 * Real.sqrt (v.1 ^ 2 + v.2 ^ 2) := mul_comm _ _

end CompactIncidence
