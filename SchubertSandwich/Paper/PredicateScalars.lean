import SchubertSandwich.Paper.SamplingGrids
import SchubertSandwich.Paper.EvaluationMargins
import SchubertSandwich.Paper.PrecisionMeshes

/-! # Exact common-denominator cube-predicate scalars

The source radius and full-mesh conditioning budget use the same positive dyadic denominator.
-/

namespace Sandwich

/-- The shared predicate denominator is strictly positive. -/
theorem predicateDenominator_pos (n s : ℕ) : 0 < predicateDenominator n s := by
  unfold predicateDenominator
  positivity

/-- The shared predicate denominator is exactly the rescaled evaluator denominator. -/
theorem predicateDenominator_eq_rescale (n s : ℕ) :
    predicateDenominator n s = 2 ^ (evaluationPrecision n s + 2) *
      2 ^ (sourcePrecision n s - coordinateDimension n - 3) := by
  rw [← pow_add, evaluation_rescale_exponent]
  rfl


/-- The source half-mesh has exactly the prescribed common-denominator numerator. -/
theorem predicate_radius_eq (n s : ℕ) :
    sourceMesh n s / 2 = (predicateRadiusNum n s : ℚ) / predicateDenominator n s := by
  unfold sourceMesh predicateRadiusNum predicateDenominator
  generalize sourcePrecision n s = N
  generalize targetPrecision n s = a
  push_cast
  simp only [pow_add, show (2 : ℚ) ^ 2 = 4 by norm_num, show (2 : ℚ) ^ 3 = 8 by norm_num]
  field_simp
  ring

/-- The real half-mesh has the same common radius fraction. -/
theorem predicate_radius_cast_eq (n s : ℕ) :
    (sourceMesh n s : ℝ) / 2 = (predicateRadiusNum n s : ℝ) / predicateDenominator n s := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (predicate_radius_eq n s)
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using h

/-- The conditioning budget uses the full source mesh at the common denominator. -/
theorem predicate_good_budget_eq (n s : ℕ) :
    targetMesh n s + (coverBound n : ℚ) * sourceMesh n s =
      (predicateGoodNum n s : ℚ) / predicateDenominator n s := by
  simp only [sourceMesh, targetMesh, predicateGoodNum, predicateDenominator, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul, pow_add]
  norm_num
  field_simp

/-- The target-box radius exponent is contained in the target precision. -/
theorem targetRadiusExponent_le_precision (n s : ℕ) :
    Nat.clog 2 (100 * n) ≤ targetPrecision n s := by
  exact (targetRadiusExponent_le_sourcePrecision n s).trans
    (sourcePrecision_le_targetPrecision n s)

/-- The existing target center has the raw-index integer numerator at the common denominator. -/
theorem targetCenter_eq_predicate_fraction (n s : ℕ) (index : TargetIndex n s)
    (i : Fin (coordinateDimension n)) :
    targetCenter n s index i = (predicateTargetNum n s (index i).val : ℚ) /
      predicateDenominator n s := by
  have hlog : Nat.clog 2 (100 * n) ≤ targetPrecision n s + sourcePrecision n s + 3 :=
    (targetRadiusExponent_le_precision n s).trans (by omega)
  unfold targetCenter targetRadius targetMesh predicateTargetNum predicateDenominator
  generalize targetPrecision n s = a at hlog ⊢
  generalize sourcePrecision n s = N at hlog ⊢
  generalize Nat.clog 2 (100 * n) = b at hlog ⊢
  generalize (index i).val = k
  push_cast
  rw [pow_sub₀ (2 : ℚ) (by norm_num) hlog]
  simp only [pow_add, show (2 : ℚ) ^ 2 = 4 by norm_num, show (2 : ℚ) ^ 3 = 8 by norm_num]
  field_simp
  ring

/-- Any target index below the target mesh scale has a fitting signed common numerator. -/
theorem predicateTargetNum_abs_lt (n s k : ℕ) (hk : k < 2 ^ targetPrecision n s) :
    |predicateTargetNum n s k| < (predicateDenominator n s : ℤ) := by
  unfold predicateTargetNum predicateDenominator
  generalize targetPrecision n s = a at hk ⊢
  generalize sourcePrecision n s = N
  generalize Nat.clog 2 (100 * n) = b
  push_cast
  have hk' : 2 * k + 1 < 2 ^ (a + 1) := by rw [pow_succ]; omega
  have hproduct : (2 * k + 1) * 2 ^ (N + 2) < 2 ^ (a + N + 3) := by
    calc
      _ < 2 ^ (a + 1) * 2 ^ (N + 2) :=
        Nat.mul_lt_mul_of_pos_right hk' (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hproduct' : (2 * (k : ℤ) + 1) * 2 ^ (N + 2) < (2 : ℤ) ^ (a + N + 3) := by
    exact_mod_cast hproduct
  have hoffset : (2 : ℤ) ^ (a + N + 3 - b) ≤ 2 ^ (a + N + 3) :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hpositive : 0 < (2 : ℤ) ^ (a + N + 3 - b) := by positivity
  have hproduct_pos : 0 < (2 * (k : ℤ) + 1) * 2 ^ (N + 2) := by positivity
  exact abs_lt.mpr ⟨by linarith only [hoffset, hproduct_pos],
    by linarith only [hproduct', hpositive]⟩

end Sandwich
