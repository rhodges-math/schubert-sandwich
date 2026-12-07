
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.RootBounds

/-! # The fixed signed-dyadic output format -/

namespace RelativizedClasses

open Polynomial

private theorem natAbs_cast_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

/-- Every root of the encoded polynomial is in the Cauchy disk for the given coefficient width. -/
theorem RootApproximationData.norm_root_le (input : RootApproximationData) {z : ℂ}
    (hz : input.polynomial.IsRoot z) :
    ‖z‖ ≤ 1 + (2 : ℝ) ^ input.coefficientBits := by
  apply root_norm_le_one_add hz
  · rw [input.natDegree_polynomial]
    change 1 ≤ ‖input.polynomial.coeff (Fin.last input.degree).val‖
    rw [input.coeff_polynomial, Complex.norm_intCast, ← natAbs_cast_real]
    have h : 1 ≤ (input.coefficient (Fin.last input.degree)).natAbs := by
      apply Nat.one_le_iff_ne_zero.mpr
      simpa using input.leading_ne_zero
    exact_mod_cast h
  · intro i hi
    rw [input.natDegree_polynomial] at hi
    let index : Fin (input.degree + 1) := ⟨i, by omega⟩
    change ‖input.polynomial.coeff index.val‖ ≤ _
    rw [input.coeff_polynomial, Complex.norm_intCast, ← natAbs_cast_real]
    exact_mod_cast (input.coefficient_fits index).le

private theorem floor_scaled_abs_le (quantity scale : ℝ) (hs : 0 < scale) :
    |((⌊scale * quantity⌋ : ℤ) : ℝ)| ≤ scale * |quantity| + 1 := by
  have hl := Int.floor_le (scale * quantity)
  have hh := Int.lt_floor_add_one (scale * quantity)
  have hball : |((⌊scale * quantity⌋ : ℤ) : ℝ) - scale * quantity| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have h := abs_add_le (((⌊scale * quantity⌋ : ℤ) : ℝ) - scale * quantity) (scale * quantity)
  rw [sub_add_cancel, abs_mul, abs_of_pos hs] at h
  linarith

private theorem floorCoordinate_fits (input : RootApproximationData) (quantity : ℝ)
    (hbound : |quantity| ≤ (2 : ℝ) ^ input.coefficientBits + 2) :
    (⌊(2 : ℝ) ^ (input.precision + 2) * quantity⌋ : ℤ).natAbs < 2 ^ input.numeratorBits := by
  let D := (2 : ℝ) ^ (input.precision + 2)
  let H := (2 : ℝ) ^ input.coefficientBits
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hH : 1 ≤ H := one_le_pow₀ (by norm_num)
  have hone : 1 ≤ D * H := by
    simpa using mul_le_mul hD hH (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1).trans hD)
  have hscale : 0 < D := zero_lt_one.trans_le hD
  have hm : |quantity| ≤ 3 * H := by change |quantity| ≤ H + 2 at hbound; linarith
  have habs := floor_scaled_abs_le quantity D hscale
  have hs : |((⌊D * quantity⌋ : ℤ) : ℝ)| < D * H * 8 := calc
    _ ≤ D * |quantity| + 1 := habs
    _ ≤ D * (3 * H) + 1 := add_le_add_left (mul_le_mul_of_nonneg_left hm hscale.le) _
    _ < _ := by linarith
  have hwidth : D * H * 8 = (2 : ℝ) ^ input.numeratorBits := by
    dsimp [D, H, RootApproximationData.numeratorBits]
    rw [show input.coefficientBits + input.precision + 5 =
      input.precision + 2 + input.coefficientBits + 3 by omega,
      pow_add (2 : ℝ) (input.precision + 2 + input.coefficientBits) 3,
      pow_add (2 : ℝ) (input.precision + 2) input.coefficientBits]
    norm_num
  rw [hwidth, ← natAbs_cast_real] at hs
  change (⌊D * quantity⌋ : ℤ).natAbs < 2 ^ input.numeratorBits
  exact_mod_cast hs

/-- Rounding a half-tolerance approximation yields both the requested final error
and the signed coordinate widths of the indexed output. -/
theorem RootApproximationData.floorApproximation_spec (input : RootApproximationData)
    {z root : ℂ} (hr : input.polynomial.IsRoot root)
    (hz : ‖z - root‖ ≤ (1 : ℝ) / (2 : ℝ) ^ (input.precision + 1)) :
    ‖(floorComplexAtPrecision z input.precision).value input.precision - root‖ ≤
        (1 : ℝ) / (2 : ℝ) ^ input.precision ∧
      ∀ imag, ((floorComplexAtPrecision z input.precision).coordinate imag).natAbs <
        2 ^ input.numeratorBits := by
  have hhalf : (1 : ℝ) / (2 : ℝ) ^ (input.precision + 1) ≤ 1 :=
    div_le_one (by positivity) |>.mpr (one_le_pow₀ (by norm_num))
  constructor
  · let approximation := (floorComplexAtPrecision z input.precision).value input.precision
    have htri := norm_add_le (approximation - z) (z - root)
    rw [sub_add_sub_cancel] at htri
    refine htri.trans ((add_le_add (floorComplexAtPrecision_error z input.precision) hz).trans ?_)
    rw [pow_succ]
    have hden : (2 : ℝ) ^ input.precision ≠ 0 := by positivity
    field_simp [hden]
    norm_num
  · have hnorm : ‖z‖ ≤ (2 : ℝ) ^ input.coefficientBits + 2 := by
      have htri := norm_add_le (z - root) root
      rw [sub_add_cancel] at htri
      linarith [hz.trans hhalf, input.norm_root_le hr]
    intro imag
    cases imag
    · exact floorCoordinate_fits input z.re ((Complex.abs_re_le_norm z).trans hnorm)
    · exact floorCoordinate_fits input z.im ((Complex.abs_im_le_norm z).trans hnorm)

end RelativizedClasses
