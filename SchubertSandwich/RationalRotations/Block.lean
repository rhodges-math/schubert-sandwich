import SchubertSandwich.RationalRotations.Radial
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Unitary disk rotations

The two-dimensional rotation block is expressed using the squared complex norm.
Its denominator is positive for every complex parameter.

## Main definitions

* `rotationBlock` is the two-dimensional unitary rotation.
* `polarRotation` evaluates this rotation in radius and angular coordinates.

## Main results

* `rotationBlock_mem_unitaryGroup` states that the block is unitary.
-/

noncomputable section

namespace RationalRotations

/-- The real denominator of a disk rotation. -/
def rotationDenom (z : ℂ) : ℝ := 1 + Complex.normSq z

/-- The denominator of a disk rotation is positive. -/
theorem rotationDenom_pos (z : ℂ) : 0 < rotationDenom z := by
  unfold rotationDenom
  linarith [Complex.normSq_nonneg z]

/-- The unitary rotation with disk parameter `z`. -/
def rotationBlock (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1 - Complex.normSq z) / rotationDenom z : ℝ),
      -(2 * star z) / (rotationDenom z : ℂ);
    (2 * z) / (rotationDenom z : ℂ),
      ((1 - Complex.normSq z) / rotationDenom z : ℝ)]

/-- The rotation block is the scalar multiple of its numerator matrix. -/
theorem rotationBlock_eq_smul (z : ℂ) :
    rotationBlock z = (1 + (Complex.normSq z : ℂ))⁻¹ •
      !![1 - (Complex.normSq z : ℂ), -2 * star z; 2 * z, 1 - (Complex.normSq z : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationBlock, rotationDenom, Matrix.smul_apply, Complex.ofReal_sub,
      div_eq_mul_inv] <;> ring

/-- The block at the zero parameter is the identity. -/
theorem rotationBlock_zero : rotationBlock 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rotationBlock, rotationDenom]

/-- Every disk rotation is unitary. -/
theorem rotationBlock_mem_unitaryGroup (z : ℂ) :
    rotationBlock z ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hdenom : rotationDenom z ≠ 0 := ne_of_gt (rotationDenom_pos z)
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    apply Complex.ext <;>
      simp [rotationBlock, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
        rotationDenom, Complex.normSq_apply] <;>
      field_simp [hdenom, rotationDenom] <;> ring

/-- The affine parameter of the open Bruhat cell represented by a disk rotation. -/
def bruhatParameter (z : ℂ) : ℂ := (1 - (Complex.normSq z : ℂ)) / (2 * z)

/-- A disk rotation factors as an open-cell representative times an upper triangular matrix. -/
theorem rotationBlock_factorization {z : ℂ} (hz : z ≠ 0) :
    rotationBlock z =
      !![bruhatParameter z, -1; 1, 0] *
        !![rotationBlock z 1 0, rotationBlock z 0 0;
          0, (rotationBlock z 1 0)⁻¹] := by
  have hdenom : (rotationDenom z : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (rotationDenom_pos z))
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [rotationBlock, bruhatParameter, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.ofReal_div, Complex.ofReal_sub, rotationDenom] <;>
      rw [← Complex.mul_conj z] <;>
      field_simp [hz, hdenom, rotationDenom] <;> ring

/-- A disk rotation with radius `r` and angular coordinate `θ`, of period one. -/
def polarRotation (r θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rotationBlock ((r : ℂ) * Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I))

/-- The polar rotation block is unitary for every real radius and angle. -/
theorem polarRotation_mem_unitaryGroup (r θ : ℝ) :
    polarRotation r θ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  rotationBlock_mem_unitaryGroup _

/-- Polar rotation entries use the rational radial factors and the angular exponential. -/
theorem polarRotation_eq (r θ : ℝ) :
    polarRotation r θ =
      !![((radialA r : ℝ) : ℂ),
          -((radialU r : ℝ) : ℂ) * star (Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I));
        ((radialU r : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I),
          ((radialA r : ℝ) : ℂ)] := by
  let phase := Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)
  change rotationBlock ((r : ℂ) * phase) =
    !![((radialA r : ℝ) : ℂ), -((radialU r : ℝ) : ℂ) * star phase;
      ((radialU r : ℝ) : ℂ) * phase, ((radialA r : ℝ) : ℂ)]
  have hphase : Complex.normSq phase = 1 := by
    dsimp only [phase]
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationBlock, rotationDenom, Complex.normSq_mul, Complex.normSq_ofReal,
      hphase, radialA, radialU, pow_two] <;> ring

/-- The real entries of a polar rotation use the real radial functions and cosine. -/
theorem polarRotation_re (r θ : ℝ) :
    (fun i j => (polarRotation r θ i j).re) =
      !![(radialA r : ℝ), -(radialU r : ℝ) * Real.cos (2 * Real.pi * θ);
        (radialU r : ℝ) * Real.cos (2 * Real.pi * θ), (radialA r : ℝ)] := by
  rw [polarRotation_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.exp_re]

/-- The imaginary entries of a polar rotation use the real radial function and sine. -/
theorem polarRotation_im (r θ : ℝ) :
    (fun i j => (polarRotation r θ i j).im) =
      !![0, (radialU r : ℝ) * Real.sin (2 * Real.pi * θ);
        (radialU r : ℝ) * Real.sin (2 * Real.pi * θ), 0] := by
  rw [polarRotation_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.exp_im]


end RationalRotations
