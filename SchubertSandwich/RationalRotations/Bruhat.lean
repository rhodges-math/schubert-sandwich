import SchubertSandwich.RationalRotations.Block
import Mathlib.Analysis.Real.Sqrt

/-!
# Disk coordinates for the rank-one Bruhat parameter

Every nonzero affine Bruhat parameter has a unique representative in the
punctured open disk. The zero parameter is represented on the unit circle.
-/

noncomputable section

namespace RationalRotations

/-- The radius of the disk representative of a complex Bruhat parameter. -/
def bruhatRadius (t : ℂ) : ℝ := Real.sqrt (1 + ‖t‖ ^ 2) - ‖t‖

/-- The inverse radius solves the quadratic equation coming from the Bruhat parameter. -/
theorem bruhatRadius_equation (t : ℂ) :
    bruhatRadius t ^ 2 + 2 * ‖t‖ * bruhatRadius t = 1 := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 + ‖t‖ ^ 2 by positivity)
  dsimp only [bruhatRadius]
  nlinarith

/-- Every inverse Bruhat radius is positive. -/
theorem bruhatRadius_pos (t : ℂ) : 0 < bruhatRadius t := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 + ‖t‖ ^ 2 by positivity)
  have hsnonneg := Real.sqrt_nonneg (1 + ‖t‖ ^ 2)
  have hnorm := norm_nonneg t
  dsimp only [bruhatRadius]
  nlinarith

/-- A nonzero Bruhat parameter has inverse radius strictly less than one. -/
theorem bruhatRadius_lt_one {t : ℂ} (ht : t ≠ 0) : bruhatRadius t < 1 := by
  have hpos := bruhatRadius_pos t
  have heq := bruhatRadius_equation t
  have hnorm : 0 < ‖t‖ := norm_pos_iff.mpr ht
  nlinarith [mul_pos hnorm hpos]

/-- The radius of the zero Bruhat parameter is the unit radius. -/
@[simp] theorem bruhatRadius_zero : bruhatRadius 0 = 1 := by
  simp [bruhatRadius]

/-- The disk representative uses the conjugate direction of the Bruhat parameter. -/
def bruhatDisk (t : ℂ) : ℂ :=
  if t = 0 then 1 else (bruhatRadius t : ℂ) * (star t / (‖t‖ : ℂ))

/-- The zero Bruhat parameter is represented by the boundary point one. -/
@[simp] theorem bruhatDisk_zero : bruhatDisk 0 = 1 := by
  simp [bruhatDisk]

/-- The complex disk representative has exactly the prescribed positive radius. -/
theorem norm_bruhatDisk (t : ℂ) : ‖bruhatDisk t‖ = bruhatRadius t := by
  by_cases ht : t = 0
  · subst t
    simp
  · have hnorm : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
    simp [bruhatDisk, ht, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (bruhatRadius_pos t), hnorm]

/-- Nonzero Bruhat parameters have representatives in the punctured open disk. -/
theorem bruhatDisk_mem_punctured {t : ℂ} (ht : t ≠ 0) :
    0 < ‖bruhatDisk t‖ ∧ ‖bruhatDisk t‖ < 1 := by
  rw [norm_bruhatDisk]
  exact ⟨bruhatRadius_pos t, bruhatRadius_lt_one ht⟩

/-- The explicit disk representative recovers its prescribed affine Bruhat parameter. -/
theorem bruhatParameter_bruhatDisk (t : ℂ) : bruhatParameter (bruhatDisk t) = t := by
  by_cases ht : t = 0
  · subst t
    simp [bruhatParameter]
  · have ha : (‖t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ht)
    have hz : bruhatDisk t ≠ 0 := norm_pos_iff.mp
      (by rw [norm_bruhatDisk]; exact bruhatRadius_pos t)
    have hprod : t * star t = (‖t‖ : ℂ) ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have heq : (1 : ℂ) - (bruhatRadius t : ℂ) ^ 2 =
        2 * (‖t‖ : ℂ) * (bruhatRadius t : ℂ) := by
      have hreal : (1 : ℝ) - bruhatRadius t ^ 2 = 2 * ‖t‖ * bruhatRadius t := by
        linarith [bruhatRadius_equation t]
      exact_mod_cast hreal
    rw [bruhatParameter, Complex.normSq_eq_norm_sq, norm_bruhatDisk,
      Complex.ofReal_pow]
    apply (div_eq_iff (mul_ne_zero (by norm_num) hz)).mpr
    rw [heq]
    simp only [bruhatDisk, ht, ite_false]
    calc
      2 * (‖t‖ : ℂ) * (bruhatRadius t : ℂ) =
          (2 * (bruhatRadius t : ℂ) / (‖t‖ : ℂ)) * (t * star t) := by
        rw [hprod]
        field_simp [ha]
      _ = t * (2 * ((bruhatRadius t : ℂ) * (star t / (‖t‖ : ℂ)))) := by ring

/-- On the closed unit disk, the Bruhat parameter norm is the scalar radial quotient. -/
theorem norm_bruhatParameter {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖bruhatParameter z‖ = (1 - ‖z‖ ^ 2) / (2 * ‖z‖) := by
  have hnonneg : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [bruhatParameter, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    norm_div, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
    Complex.normSq_eq_norm_sq, abs_of_nonneg hnonneg]

/-- The Bruhat parameter is injective on the punctured open disk. -/
theorem bruhatParameter_injective : Set.InjOn bruhatParameter
    {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} := by
  intro z hz w hw heq
  have hnorm := congrArg norm heq
  rw [norm_bruhatParameter hz.2.le, norm_bruhatParameter hw.2.le] at hnorm
  have hcross := (div_eq_div_iff
    (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hz.1.ne')
    (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hw.1.ne')).mp hnorm
  have hfactor : (‖z‖ - ‖w‖) * (1 + ‖z‖ * ‖w‖) = 0 := by nlinarith only [hcross]
  have hradius : ‖z‖ = ‖w‖ := by
    rcases mul_eq_zero.mp hfactor with hzero | hzero
    · exact sub_eq_zero.mp hzero
    · have : 0 < 1 + ‖z‖ * ‖w‖ := by positivity
      exact False.elim (this.ne' hzero)
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz.1
  have hw0 : w ≠ 0 := norm_pos_iff.mp hw.1
  have hnum : (1 : ℂ) - (Complex.normSq w : ℂ) ≠ 0 := by
    have hreal : (1 : ℝ) - Complex.normSq w ≠ 0 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [hw.1, hw.2]
    exact_mod_cast hreal
  have hquotient : ((1 : ℂ) - (Complex.normSq w : ℂ)) / (2 * z) =
      ((1 : ℂ) - (Complex.normSq w : ℂ)) / (2 * w) := by
    simpa only [bruhatParameter, Complex.normSq_eq_norm_sq, hradius] using heq
  have hdenominator := (div_eq_div_iff (mul_ne_zero (by norm_num) hz0)
    (mul_ne_zero (by norm_num) hw0)).mp hquotient
  exact (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    (mul_left_cancel₀ hnum hdenominator)).symm

/-- Every affine parameter has a nonzero representative in the closed unit disk. -/
theorem exists_bruhatDisk (t : ℂ) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ ≤ 1 ∧ bruhatParameter z = t := by
  refine ⟨bruhatDisk t, norm_pos_iff.mp ?_, ?_, bruhatParameter_bruhatDisk t⟩
  · rw [norm_bruhatDisk]
    exact bruhatRadius_pos t
  · by_cases ht : t = 0
    · subst t
      simp
    · exact (bruhatDisk_mem_punctured ht).2.le

end RationalRotations
