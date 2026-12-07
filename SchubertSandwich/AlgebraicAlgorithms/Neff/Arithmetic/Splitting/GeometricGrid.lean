
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.RayPanels
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Log

/-! # Geometric radii for the splitting ray panels -/

namespace PolynomialSystems

/-- The dyadic start radius is multiplied by the same rational factor at each step. -/
noncomputable def neffGeometricRadius (denominator precision step : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ precision * (1 + 1 / (denominator : ℝ)) ^ step

/-- The geometric progression doubles after a number of steps equal to the
denominator of its increment. -/
theorem two_le_neffGeometricBlock {denominator : ℕ} (hden : 0 < denominator) :
    2 ≤ (1 + 1 / (denominator : ℝ)) ^ denominator := by
  have hd : 0 < (denominator : ℝ) := by exact_mod_cast hden
  have h := one_add_mul_le_pow (a := (1 / (denominator : ℝ)))
    (by linarith [one_div_pos.mpr hd]) denominator
  have he : (denominator : ℝ) * (1 / (denominator : ℝ)) = 1 := by field_simp
  linarith only [h, he]

/-- The number of geometric panels needed to pass a power-of-two radius
is linear in the sum of the radius exponent and the start precision. -/
theorem pow_two_le_neffGeometricRadius {denominator : ℕ} (hden : 0 < denominator)
    (precision radiusExponent : ℕ) :
    (2 : ℝ) ^ radiusExponent ≤ neffGeometricRadius denominator precision
      (denominator * (precision + radiusExponent)) := by
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
    (two_le_neffGeometricBlock hden) (precision + radiusExponent)
  rw [neffGeometricRadius, pow_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow (by positivity))
  rw [pow_add, ← mul_assoc, div_pow, one_pow, one_div_mul_cancel (by positivity), one_mul]

/-- A positive degree gives both enough slope bands and a step short enough
for the quarter-distance panel condition. -/
theorem neffGeometricStep_small {degree : ℕ} (hdegree : 0 < degree)
    {band : ℕ} (hband : band < 2 * degree + 1) :
    let D := (degree : ℝ) * (2 * degree + 1)
    let low := (band : ℝ) / D
    let high := ((band : ℝ) + 1) / D
    let bound := (degree : ℝ)⁻¹
    let step := 1 / (64 * (degree : ℝ) ^ 2)
    0 ≤ low ∧ low < high ∧ high ≤ bound ∧ bound ≤ 1 ∧
      4 * step * (1 + bound ^ 2) ≤ (high - low) / 2 := by
  let n := (degree : ℝ)
  let D := n * (2 * n + 1)
  have hn : 0 < n := by change 0 < (degree : ℝ); exact_mod_cast hdegree
  have hn₁ : 1 ≤ n := by
    change (1 : ℝ) ≤ (degree : ℝ)
    exact_mod_cast hdegree
  have hD : 0 < D := by dsimp [D]; positivity
  have hb : (band : ℝ) + 1 ≤ 2 * n + 1 := by
    change (band : ℝ) + 1 ≤ 2 * (degree : ℝ) + 1
    exact_mod_cast (show band + 1 ≤ 2 * degree + 1 by omega)
  have hInv : n⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn₁
  have hDiff : ((band : ℝ) + 1) / D - (band : ℝ) / D = 1 / D := by
    rw [← sub_div]
    congr 1
    ring
  change 0 ≤ (band : ℝ) / D ∧ (band : ℝ) / D < ((band : ℝ) + 1) / D ∧
    ((band : ℝ) + 1) / D ≤ n⁻¹ ∧ n⁻¹ ≤ 1 ∧ _
  refine ⟨by positivity, div_lt_div_of_pos_right (by linarith) hD, ?_, hInv, ?_⟩
  · apply (div_le_iff₀ hD).mpr
    dsimp [D]
    rw [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
    exact hb
  · rw [hDiff]
    have hsq : n⁻¹ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (inv_pos.mpr hn).le hInv 2
    have h4 : 4 * (1 / (64 * n ^ 2)) * (1 + n⁻¹ ^ 2) ≤ 1 / (8 * n ^ 2) := by
      calc
        _ ≤ 4 * (1 / (64 * n ^ 2)) * 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
    refine h4.trans ?_
    have hD8 : 2 * D ≤ 8 * n ^ 2 := by
      dsimp [D]
      nlinarith [mul_nonneg hn.le (sub_nonneg.mpr hn₁)]
    rw [_root_.div_div, mul_comm D]
    apply one_div_le_one_div_of_le (by positivity)
    exact hD8

end PolynomialSystems
