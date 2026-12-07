import SchubertSandwich.CompactIncidence.IncidenceMap
import SchubertSandwich.CompactIncidence.MatrixCoordinates
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Normed

/-! # Smooth disk rotations

The real denominator of a disk rotation is strictly positive everywhere. Thus the
rotation is smooth on the whole complex plane, including every radial extension.
-/

namespace CompactIncidence

open RationalRotations
open scoped Matrix.Norms.Frobenius

/-- Complex squared norm is a smooth real-valued function. -/
theorem contDiff_complex_normSq (k : WithTop ℕ∞) : ContDiff ℝ k Complex.normSq := by
  have hre : ContDiff ℝ k (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ k (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  change ContDiff ℝ k (fun z : ℂ => z.re * z.re + z.im * z.im)
  exact (hre.mul hre).add (him.mul him)

/-- The full-turn phase is smooth on the real line. -/
theorem contDiff_unitPhase (k : WithTop ℕ∞) : ContDiff ℝ k unitPhase := by
  have hangle : ContDiff ℝ k (fun θ : ℝ => (2 * Real.pi * θ : ℝ)) :=
    contDiff_const.mul contDiff_id
  exact ((Complex.ofRealCLM.contDiff.comp hangle).mul contDiff_const).cexp

/-- Every entry of the disk rotation is smooth on the entire complex plane. -/
theorem contDiff_rotationBlock_entry (k : WithTop ℕ∞) (i j : Fin 2) :
    ContDiff ℝ k (fun z => rotationBlock z i j) := by
  have hnorm := contDiff_complex_normSq k
  have hden : ContDiff ℝ k rotationDenom := contDiff_const.add hnorm
  have hdiag : ContDiff ℝ k (fun z : ℂ => ((1 - Complex.normSq z) / rotationDenom z : ℝ)) :=
    (contDiff_const.sub hnorm).div hden (fun z => (rotationDenom_pos z).ne')
  have hinv : ContDiff ℝ k (fun z : ℂ => (rotationDenom z : ℂ)⁻¹) :=
    (Complex.ofRealCLM.contDiff.comp hden).fun_inv
      (fun z => Complex.ofReal_ne_zero.mpr (rotationDenom_pos z).ne')
  fin_cases i <;> fin_cases j
  · exact Complex.ofRealCLM.contDiff.comp hdiag
  · change ContDiff ℝ k (fun z : ℂ => -(2 * star z) / (rotationDenom z : ℂ))
    have hnum : ContDiff ℝ k (fun z : ℂ => -(2 * star z)) :=
      (contDiff_const.mul Complex.conjCLE.contDiff).neg
    simpa only [div_eq_mul_inv] using hnum.mul hinv
  · change ContDiff ℝ k (fun z : ℂ => 2 * z / (rotationDenom z : ℂ))
    have hnum : ContDiff ℝ k (fun z : ℂ => 2 * z) := contDiff_const.mul contDiff_id
    simpa only [div_eq_mul_inv] using hnum.mul hinv
  · exact Complex.ofRealCLM.contDiff.comp hdiag

/-- The disk rotation matrix is smooth in its two real parameter coordinates. -/
theorem contDiff_rotationBlock (k : WithTop ℕ∞) : ContDiff ℝ k rotationBlock :=
  contDiff_matrix_iff.mpr fun i j => contDiff_rotationBlock_entry k i j

end CompactIncidence
