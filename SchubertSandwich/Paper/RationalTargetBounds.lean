import SchubertSandwich.Paper.RationalTargetData

/-! # Polynomial bit bounds for the rational-target comparisons -/

noncomputable section

namespace Sandwich.RationalTargetRecord

open Complexity Encodings LinearProgramming

variable (x : RationalTargetRecord)

/-- All unscaled inputs have magnitude at most two to this exponent. -/
def inputBudget : ℕ :=
  3 * centerScaleExponent x.rank x.exponent + coverBound x.rank +
    x.centerWidth +
    x.dim * rationalTargetFieldWidth x.targetCode + 2 * rationalTargetFieldWidth x.targetCode + 2

/-- The rescaling uses two products and one subtraction. -/
def comparisonBudget : ℕ := 4 * x.inputBudget + 1

/-- The slab additionally uses integer row-reduction minors. -/
def slabBudget : ℕ :=
  x.dim + inverseMinorExp x.dim x.comparisonBudget + 3 * x.comparisonBudget

/-- A common word width for the inverse, slab, and marker comparisons. -/
def width : ℕ :=
  inverseTestWidth x.dim x.comparisonBudget x.comparisonBudget x.comparisonBudget
    x.comparisonBudget x.comparisonBudget x.comparisonBudget x.comparisonBudget +
    12 * (x.dim + x.slabBudget + 1) + x.inputBudget

/-- The working width covers all cleared inverse comparisons. -/
theorem width_ge_comparison :
    inverseTestWidth x.dim x.comparisonBudget x.comparisonBudget x.comparisonBudget
      x.comparisonBudget x.comparisonBudget x.comparisonBudget x.comparisonBudget ≤ x.width :=
  Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)

/-- The working width covers the slab products, sums, and comparisons. -/
theorem width_ge_slab : 12 * (x.dim + x.slabBudget + 1) ≤ x.width := by
  unfold width
  omega

/-- The working width can also evaluate the original center coefficients. -/
theorem width_ge_center : x.centerWidth ≤ x.width := by
  unfold width inputBudget
  omega

/-- The working width can read each binary target field. -/
theorem width_ge_target : rationalTargetFieldWidth x.targetCode ≤ x.width := by
  unfold width inputBudget
  omega

/-- The slab budget covers all inputs of the inverse comparisons. -/
theorem comparison_le_slab : x.comparisonBudget ≤ x.slabBudget := by
  unfold slabBudget
  omega

private theorem pow_bound {a : ℤ} {b c : ℕ} (h : |a| ≤ (2 : ℤ) ^ b) (hbc : b ≤ c) :
    |a| ≤ (2 : ℤ) ^ c :=
  h.trans (pow_le_pow_right₀ (by norm_num) hbc)

private theorem abs_two_pow (p : ℕ) : |(2 : ℤ) ^ p| ≤ (2 : ℤ) ^ p := by
  rw [abs_of_nonneg (by positivity)]

private theorem coverBound_abs (n : ℕ) : |(coverBound n : ℤ)| ≤ (2 : ℤ) ^ coverBound n := by
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast (coverBound n).lt_two_pow_self.le

/-- The center denominator satisfies the unscaled input budget. -/
theorem scale_bound : |x.scale| ≤ (2 : ℤ) ^ x.inputBudget :=
  pow_bound (abs_two_pow _) (by unfold inputBudget; omega)

/-- The conditioning numerator satisfies the unscaled input budget. -/
theorem budget_bound : |x.budget| ≤ (2 : ℤ) ^ x.inputBudget := by
  change |2 ^ (centerScaleExponent x.rank x.exponent - 3 * x.exponent) +
    (coverBound x.rank : ℤ) * 2 ^ (centerScaleExponent x.rank x.exponent - x.exponent)| ≤ _
  apply pow_bound (abs_add_le_two_pow (abs_two_pow _)
    (abs_mul_le_two_pow (coverBound_abs _) (abs_two_pow _)))
  unfold inputBudget
  omega

private theorem boxed_scale_bound : |x.boxScale| ≤ (2 : ℤ) ^ x.inputBudget := by
  rw [abs_of_nonneg (by positivity)]
  apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2)
    (show coverBound x.rank ≤ x.inputBudget by unfold inputBudget; omega))
  exact_mod_cast Nat.succ_le_of_lt (coverBound x.rank).lt_two_pow_self

private theorem radiusNum_bound :
    |centerRadiusNum x.rank x.exponent| ≤ (2 : ℤ) ^ x.inputBudget :=
  pow_bound (abs_two_pow _) (by unfold inputBudget; omega)

private theorem errorNum_bound :
    |centerErrorNum x.rank x.exponent| ≤ (2 : ℤ) ^ x.inputBudget :=
  pow_bound (abs_mul_le_two_pow (coverBound_abs _) (abs_two_pow _))
    (by unfold inputBudget; omega)

private theorem center_fit_bound {v : ℤ} (h : Fits x.centerWidth v) :
    |v| ≤ (2 : ℤ) ^ x.inputBudget :=
  pow_bound h.le (by unfold inputBudget; omega)

/-- Every integer Jacobian entry satisfies the unscaled input budget. -/
theorem jacobian_bound (i j : ℕ) : |x.jacobian i j| ≤ (2 : ℤ) ^ x.inputBudget :=
  x.center_fit_bound (x.coordinate_fits _ _)

/-- The marker numerator satisfies the unscaled input budget. -/
theorem marker_bound : |x.centerMarker| ≤ (2 : ℤ) ^ x.inputBudget :=
  x.center_fit_bound x.marker_fits

private theorem value_bound (i : ℕ) : |x.value i| ≤ (2 : ℤ) ^ x.inputBudget :=
  x.center_fit_bound (x.coordinate_fits _ _)

private theorem targetDen_bound : |x.targetDen| ≤ (2 : ℤ) ^ x.inputBudget :=
  pow_bound (rationalTargetCommonDen_bound x.targetCode x.dim) (by unfold inputBudget; omega)

private theorem targetNum_bound (i : ℕ) : |x.targetNum i| ≤ (2 : ℤ) ^ x.inputBudget :=
  pow_bound (rationalTargetCommonNum_bound x.targetCode x.dim i) (by unfold inputBudget; omega)

/-- The comparison budget dominates the unscaled input budget. -/
theorem input_le_comparison : x.inputBudget ≤ x.comparisonBudget := by
  unfold comparisonBudget
  omega

/-- An unscaled input also satisfies the inverse-comparison budget. -/
theorem lift_bound {a : ℤ} (ha : |a| ≤ (2 : ℤ) ^ x.inputBudget) :
    |a| ≤ (2 : ℤ) ^ x.comparisonBudget := pow_bound ha x.input_le_comparison

/-- An inverse-comparison input also satisfies the slab budget. -/
theorem lift_slab_bound {a : ℤ} (ha : |a| ≤ (2 : ℤ) ^ x.comparisonBudget) :
    |a| ≤ (2 : ℤ) ^ x.slabBudget := pow_bound ha x.comparison_le_slab

/-- The failed-test box multiplier fits the comparison budget. -/
theorem boxScale_bound : |x.boxScale| ≤ (2 : ℤ) ^ x.comparisonBudget :=
  x.lift_bound x.boxed_scale_bound

private theorem product_bound {a b : ℤ}
    (ha : |a| ≤ (2 : ℤ) ^ x.inputBudget) (hb : |b| ≤ (2 : ℤ) ^ x.inputBudget) :
    |a * b| ≤ (2 : ℤ) ^ x.comparisonBudget :=
  pow_bound (abs_mul_le_two_pow ha hb) (by unfold comparisonBudget; omega)

/-- The product of the two denominators fits the comparison budget. -/
theorem combinedScale_bound : |x.combinedScale| ≤ (2 : ℤ) ^ x.comparisonBudget :=
  x.product_bound x.targetDen_bound x.scale_bound

/-- The rescaled half-mesh numerator fits the comparison budget. -/
theorem radius_bound : |x.radius| ≤ (2 : ℤ) ^ x.comparisonBudget :=
  x.product_bound x.targetDen_bound x.radiusNum_bound

/-- The rescaled affine error numerator fits the comparison budget. -/
theorem error_bound : |x.error| ≤ (2 : ℤ) ^ x.comparisonBudget :=
  x.product_bound x.targetDen_bound x.errorNum_bound

/-- Every rescaled matrix entry fits the comparison budget. -/
theorem matrix_bound (i j : ℕ) : |x.matrix i j| ≤ (2 : ℤ) ^ x.comparisonBudget :=
  x.product_bound x.targetDen_bound (x.jacobian_bound i j)

/-- The cleared difference between target and value fits the comparison budget. -/
theorem residual_bound (i : ℕ) : |x.residual i| ≤ (2 : ℤ) ^ x.comparisonBudget := by
  have h := abs_sub_le_two_pow (abs_mul_le_two_pow x.scale_bound (x.targetNum_bound i))
    (abs_mul_le_two_pow x.targetDen_bound (x.value_bound i))
  have hb : x.inputBudget + x.inputBudget + (x.inputBudget + x.inputBudget) + 1 =
      x.comparisonBudget := by unfold comparisonBudget; omega
  rw [hb] at h
  exact h

/-- The computed normal numerator fits the slab budget. -/
theorem normal_bound (i : ℕ) : |x.normal i| ≤ (2 : ℤ) ^ x.slabBudget := by
  apply pow_bound (slabNormalNumerator_abs_le (d := x.dim)
    (fun a _ b _ => x.lift_bound (x.jacobian_bound a b))
    x.scale (x.lift_bound x.scale_bound) i)
  unfold slabBudget
  omega

end Sandwich.RationalTargetRecord
