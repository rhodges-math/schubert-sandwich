import SchubertSandwich.CompactIncidence.PhaseMatrix
import SchubertSandwich.CompactIncidence.AngularBounds
import SchubertSandwich.CompactIncidence.MatrixCoordinates
import Mathlib.Tactic.FinCases

/-! # Polar rotation derivatives

The radial and angular first and second derivatives retain the same two-by-two phase
matrix form. All formulas hold on the entire real plane of radii and angular lifts.
-/

noncomputable section

namespace CompactIncidence

open RationalRotations
open scoped Matrix.Norms.Frobenius

/-- The polar rotation expressed using its radial and phase factors. -/
theorem polarRotation_eq_phaseMatrix (r θ : ℝ) :
    polarRotation r θ = phaseMatrix (radialA r) (radialU r) (unitPhase θ) :=
  polarRotation_eq r θ

/-- The radial first derivative of the polar rotation. -/
def polarRadialDeriv (r θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  phaseMatrix (radialADeriv r) (radialUDeriv r) (unitPhase θ)

/-- The angular first derivative of the polar rotation. -/
def polarAngularDeriv (r θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  phaseMatrix 0 (radialU r) (unitPhaseDeriv θ)

/-- The radial second derivative of the polar rotation. -/
def polarRadialSecond (r θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  phaseMatrix (radialASecond r) (radialUSecond r) (unitPhase θ)

/-- The angular second derivative of the polar rotation. -/
def polarAngularSecond (r θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  phaseMatrix 0 (radialU r) (unitPhaseSecond θ)

/-- The mixed radial-angular derivative of the polar rotation. -/
def polarMixedDeriv (r θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  phaseMatrix 0 (radialUDeriv r) (unitPhaseDeriv θ)

/-- Differentiation in the radial variable gives the radial phase-matrix formula. -/
theorem hasDerivAt_polarRotation_radial (r θ : ℝ) :
    HasDerivAt (fun t => polarRotation t θ) (polarRadialDeriv r θ) r := by
  have ha := (hasDerivAt_radialA r).ofReal_comp
  have hu := (hasDerivAt_radialU r).ofReal_comp
  apply hasDerivAt_matrix_iff.mpr
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [polarRotation_eq_phaseMatrix, polarRadialDeriv, phaseMatrix_apply] using ha
  · simpa [polarRotation_eq_phaseMatrix, polarRadialDeriv, phaseMatrix_apply, neg_mul] using
      (hu.mul_const (star (unitPhase θ))).fun_neg
  · simpa [polarRotation_eq_phaseMatrix, polarRadialDeriv, phaseMatrix_apply] using
      hu.mul_const (unitPhase θ)
  · simpa [polarRotation_eq_phaseMatrix, polarRadialDeriv, phaseMatrix_apply] using ha

/-- Differentiating twice radially gives the second radial formula. -/
theorem hasDerivAt_polarRadialDeriv_radial (r θ : ℝ) :
    HasDerivAt (fun t => polarRadialDeriv t θ) (polarRadialSecond r θ) r := by
  have ha := (hasDerivAt_radialADeriv r).ofReal_comp
  have hu := (hasDerivAt_radialUDeriv r).ofReal_comp
  apply hasDerivAt_matrix_iff.mpr
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [polarRadialDeriv, polarRadialSecond, phaseMatrix_apply] using ha
  · simpa [polarRadialDeriv, polarRadialSecond, phaseMatrix_apply, neg_mul] using
      (hu.mul_const (star (unitPhase θ))).fun_neg
  · simpa [polarRadialDeriv, polarRadialSecond, phaseMatrix_apply] using
      hu.mul_const (unitPhase θ)
  · simpa [polarRadialDeriv, polarRadialSecond, phaseMatrix_apply] using ha

/-- Differentiation in the angular variable gives the angular phase-matrix formula. -/
theorem hasDerivAt_polarRotation_angular (r θ : ℝ) :
    HasDerivAt (fun t => polarRotation r t) (polarAngularDeriv r θ) θ := by
  have hphase := hasDerivAt_unitPhase θ
  have hstar := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt θ hphase
  apply hasDerivAt_matrix_iff.mpr
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [polarRotation_eq_phaseMatrix, polarAngularDeriv, phaseMatrix_apply] using
      hasDerivAt_const θ ((radialA r : ℝ) : ℂ)
  · simpa [polarRotation_eq_phaseMatrix, polarAngularDeriv, phaseMatrix_apply, neg_mul] using
      (hstar.const_mul ((radialU r : ℝ) : ℂ)).fun_neg
  · simpa [polarRotation_eq_phaseMatrix, polarAngularDeriv, phaseMatrix_apply] using
      hphase.const_mul ((radialU r : ℝ) : ℂ)
  · simpa [polarRotation_eq_phaseMatrix, polarAngularDeriv, phaseMatrix_apply] using
      hasDerivAt_const θ ((radialA r : ℝ) : ℂ)

/-- Differentiating twice angularly gives the second angular formula. -/
theorem hasDerivAt_polarAngularDeriv_angular (r θ : ℝ) :
    HasDerivAt (fun t => polarAngularDeriv r t) (polarAngularSecond r θ) θ := by
  have hphase := hasDerivAt_unitPhaseDeriv θ
  have hstar := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt θ hphase
  apply hasDerivAt_matrix_iff.mpr
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [polarAngularDeriv, polarAngularSecond, phaseMatrix_apply] using
      hasDerivAt_const θ (0 : ℂ)
  · simpa [polarAngularDeriv, polarAngularSecond, phaseMatrix_apply, neg_mul] using
      (hstar.const_mul ((radialU r : ℝ) : ℂ)).fun_neg
  · simpa [polarAngularDeriv, polarAngularSecond, phaseMatrix_apply] using
      hphase.const_mul ((radialU r : ℝ) : ℂ)
  · simpa [polarAngularDeriv, polarAngularSecond, phaseMatrix_apply] using
      hasDerivAt_const θ (0 : ℂ)

/-- Angular differentiation of the radial derivative gives the mixed derivative. -/
theorem hasDerivAt_polarRadialDeriv_angular (r θ : ℝ) :
    HasDerivAt (fun t => polarRadialDeriv r t) (polarMixedDeriv r θ) θ := by
  have hphase := hasDerivAt_unitPhase θ
  have hstar := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt θ hphase
  apply hasDerivAt_matrix_iff.mpr
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [polarRadialDeriv, polarMixedDeriv, phaseMatrix_apply] using
      hasDerivAt_const θ ((radialADeriv r : ℝ) : ℂ)
  · simpa [polarRadialDeriv, polarMixedDeriv, phaseMatrix_apply, neg_mul] using
      (hstar.const_mul ((radialUDeriv r : ℝ) : ℂ)).fun_neg
  · simpa [polarRadialDeriv, polarMixedDeriv, phaseMatrix_apply] using
      hphase.const_mul ((radialUDeriv r : ℝ) : ℂ)
  · simpa [polarRadialDeriv, polarMixedDeriv, phaseMatrix_apply] using
      hasDerivAt_const θ ((radialADeriv r : ℝ) : ℂ)

/-- Radial differentiation of the angular derivative gives the same mixed derivative. -/
theorem hasDerivAt_polarAngularDeriv_radial (r θ : ℝ) :
    HasDerivAt (fun t => polarAngularDeriv t θ) (polarMixedDeriv r θ) r := by
  have hu := (hasDerivAt_radialU r).ofReal_comp
  apply hasDerivAt_matrix_iff.mpr
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [polarAngularDeriv, polarMixedDeriv, phaseMatrix_apply] using
      hasDerivAt_const r (0 : ℂ)
  · simpa [polarAngularDeriv, polarMixedDeriv, phaseMatrix_apply, neg_mul] using
      (hu.mul_const (star (unitPhaseDeriv θ))).fun_neg
  · simpa [polarAngularDeriv, polarMixedDeriv, phaseMatrix_apply] using
      hu.mul_const (unitPhaseDeriv θ)
  · simpa [polarAngularDeriv, polarMixedDeriv, phaseMatrix_apply] using
      hasDerivAt_const r (0 : ℂ)

end CompactIncidence
