import SchubertSandwich.RationalRotations.Bruhat
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Normalized scalar polar coordinates

Angles are normalized to the half-open interval `[0,1)`. Nonzero complex
numbers have unique positive-radius polar coordinates with that normalization.
-/

noncomputable section

namespace RationalRotations

/-- The argument in turns, normalized to the half-open unit interval. -/
def polarAngle (z : ℂ) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (Complex.arg z) / (2 * Real.pi)

/-- Every normalized polar angle lies in the half-open unit interval. -/
theorem polarAngle_mem (z : ℂ) : polarAngle z ∈ Set.Ico 0 1 := by
  have hmod := toIcoMod_mem_Ico' Real.two_pi_pos (Complex.arg z)
  exact ⟨div_nonneg hmod.1 Real.two_pi_pos.le,
    (div_lt_one Real.two_pi_pos).mpr hmod.2⟩

/-- Period normalization leaves the complex angular exponential unchanged. -/
theorem exp_polarAngle (z : ℂ) :
    Complex.exp (((2 * Real.pi * polarAngle z : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
  have hcancel : 2 * Real.pi * polarAngle z =
      toIcoMod Real.two_pi_pos 0 (Complex.arg z) := by
    dsimp only [polarAngle]
    field_simp
  rw [hcancel, toIcoMod, Complex.ofReal_sub, Complex.ofReal_zsmul,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact Complex.exp_mul_I_periodic.sub_zsmul_eq _

/-- Normalized radius and angle reconstruct every complex number, including zero. -/
theorem norm_mul_exp_polarAngle (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp (((2 * Real.pi * polarAngle z : ℝ) : ℂ) * Complex.I) = z := by
  rw [exp_polarAngle]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- One full half-open turn contains no duplicate angular exponentials. -/
theorem angular_exp_injective : Set.InjOn
    (fun θ : ℝ => Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I))
    (Set.Ico 0 1) := by
  intro θ hθ φ hφ heq
  have hθrad : 2 * Real.pi * θ ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨mul_nonneg Real.two_pi_pos.le hθ.1, by nlinarith [hθ.2, Real.pi_pos]⟩
  have hφrad : 2 * Real.pi * φ ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨mul_nonneg Real.two_pi_pos.le hφ.1, by nlinarith [hφ.2, Real.pi_pos]⟩
  have hcircle : Circle.exp (2 * Real.pi * θ) = Circle.exp (2 * Real.pi * φ) :=
    Subtype.ext heq
  have hrad := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi)
    (by simp) hθrad hφrad hcircle
  exact mul_left_cancel₀ Real.two_pi_pos.ne' hrad

/-- The norm of a nonnegative-radius polar parameter is the radius. -/
theorem norm_polar_parameter {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr]

/-- Positive-radius polar coordinates are unique with normalized angles. -/
theorem polar_coordinates_unique {r s θ φ : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hθ : θ ∈ Set.Ico 0 1) (hφ : φ ∈ Set.Ico 0 1)
    (heq : (r : ℂ) * Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) =
      (s : ℂ) * Complex.exp (((2 * Real.pi * φ : ℝ) : ℂ) * Complex.I)) :
    r = s ∧ θ = φ := by
  have hradius := congrArg norm heq
  rw [norm_polar_parameter hr.le, norm_polar_parameter hs.le] at hradius
  refine ⟨hradius, angular_exp_injective hθ hφ ?_⟩
  rw [← hradius] at heq
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') heq

/-- Every nonzero closed-disk parameter has normalized closed-cube polar coordinates. -/
theorem exists_polar_coordinates {z : ℂ} (hz : z ≠ 0) (hbound : ‖z‖ ≤ 1) :
    ∃ r θ : ℝ, 0 < r ∧ r ≤ 1 ∧ θ ∈ Set.Ico 0 1 ∧
      (r : ℂ) * Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) = z := by
  exact ⟨‖z‖, polarAngle z, norm_pos_iff.mpr hz, hbound, polarAngle_mem z,
    norm_mul_exp_polarAngle z⟩

/-- Every affine Bruhat parameter is realized by a positive-radius closed-cube rotation. -/
theorem exists_polar_bruhat (t : ℂ) :
    ∃ r θ : ℝ, 0 < r ∧ r ≤ 1 ∧ θ ∈ Set.Ico 0 1 ∧
      bruhatParameter ((r : ℂ) *
        Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)) = t := by
  obtain ⟨z, hz, hbound, hparameter⟩ := exists_bruhatDisk t
  obtain ⟨r, θ, hr, hrbound, hθ, hpolar⟩ := exists_polar_coordinates hz hbound
  exact ⟨r, θ, hr, hrbound, hθ, hpolar ▸ hparameter⟩

/-- Every unit complex number has a unique angular coordinate in one half-open turn. -/
theorem exists_unique_unit_phase {z : ℂ} (hz : ‖z‖ = 1) :
    ∃! θ : ℝ, θ ∈ Set.Ico 0 1 ∧
      Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) = z := by
  have hphase := norm_mul_exp_polarAngle z
  rw [hz, Complex.ofReal_one, one_mul] at hphase
  refine ⟨polarAngle z, ⟨polarAngle_mem z, hphase⟩, ?_⟩
  intro θ hθ
  exact angular_exp_injective hθ.1 (polarAngle_mem z) (hθ.2.trans hphase.symm)

end RationalRotations
