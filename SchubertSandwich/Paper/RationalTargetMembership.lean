import SchubertSandwich.Paper.RationalTargetData
import SchubertSandwich.Paper.DyadicCubeSets
import SchubertSandwich.Paper.IntegerConditioning
import SchubertSandwich.LinearProgramming.Matrix.RowReductionNumerators

/-! # Exact witness membership at a rational target -/

noncomputable section

namespace Sandwich.RationalTargetRecord

open Complexity Encodings LinearProgramming CubeCovers Matrix

attribute [local irreducible] inputDimension cubeCenterCoefficientData
  cubeCenterCoordinateNumerator cubeCenterMarkerNumerator

variable (x : RationalTargetRecord)

/-- The real point represented by the binary signed numerators and denominators. -/
def target (i : Fin x.dim) : ℝ := rationalTargetPoint x.targetNum x.targetDen i

private theorem linear_eq (i j : Fin x.dim) :
    x.data.linear i j = (x.jacobian i j : ℚ) / (x.scale : ℚ) := by
  rfl

private theorem value_eq (i : Fin x.dim) :
    x.data.value i = (x.value i : ℚ) / (x.scale : ℚ) := by
  rfl

private theorem radius_eq :
    (((centerRadiusNum x.rank x.exponent : ℚ) / (x.scale : ℚ) : ℚ) : ℝ) =
      (dyadicCubeSide x.exponent : ℝ) / 2 := by
  rw [centerRadiusNum_fraction, Rat.cast_div, Rat.cast_ofNat]

private theorem error_eq :
    (((centerErrorNum x.rank x.exponent : ℚ) / (x.scale : ℚ) : ℚ) : ℝ) =
      dyadicCubeError x.rank x.exponent := by
  rw [centerErrorNum_fraction]
  simp only [dyadicCubeError, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_ofNat]

/-- The exact marker comparison is equivalent to retention. -/
theorem retained_iff : x.Retained ↔ x.data.marker ≤ 1 := by
  have hD : (0 : ℚ) < (x.scale : ℚ) := by exact_mod_cast centerScale_pos x.rank x.exponent
  change _ ↔ (x.centerMarker : ℚ) / (x.scale : ℚ) ≤ 1
  rw [div_le_iff₀ hD, one_mul]
  exact Int.cast_le.symm

/-- The exact inverse-conditioning test is equivalent to the geometric passing test. -/
theorem pass_iff : x.Pass ↔ dyadicCubeGood x.exponent x.data := by
  have hD := centerScale_pos x.rank x.exponent
  have hb : 0 ≤ x.budget := by
    change 0 ≤ centerGoodNum x.rank x.exponent
    unfold centerGoodNum
    positivity
  have hbudget : dyadicCubeEvalError x.exponent +
      (coverBound x.rank : ℚ) * dyadicCubeSide x.exponent = (x.budget : ℚ) / (x.scale : ℚ) := by
    rw [centerGoodNum_fraction]
    simp only [dyadicCubeEvalError, dyadicCubeSide, Nat.mul_comm 3 x.exponent, pow_mul, inv_pow]
  change x.Pass ↔ x.data.Good (dyadicCubeEvalError x.exponent : ℝ)
    (coverBound x.rank : ℝ) (dyadicCubeSide x.exponent : ℝ)
  rw [← Rat.cast_natCast, x.data.good_cast_iff,
    rationalGood_iff_integer_rows x.data x.jacobian x.scale hD.ne' x.linear_eq
      (dyadicCubeEvalError x.exponent) (coverBound x.rank) (dyadicCubeSide x.exponent)
      x.budget x.scale hD hb hbudget]
  unfold Pass inverseGoodTest
  apply and_congr_right
  intro hdet
  simp_rw [safeInverseDen_of_regular x.jacobian x.dim hdet,
    safeInverseRowSum_of_regular x.jacobian x.dim x.scale _ hdet]
  exact Nat.forall_lt_iff_fin

/-- On a passing cube, the strict comparison is equivalent to geometric core membership. -/
theorem core_iff (h : dyadicCubeGood x.exponent x.data) :
    x.Core ↔ x.target ∈ dyadicCubeInner x.exponent x.data := by
  rw [dyadicCubeInner, dite_eq_left h.1, ← x.error_eq, ← x.radius_eq]
  exact (mem_innerSet_rationalTarget_iff x.data x.jacobian x.value x.targetNum
    x.scale x.targetDen (centerRadiusNum x.rank x.exponent) (centerErrorNum x.rank x.exponent)
    (centerScale_pos _ _) (rationalTargetCommonDen_pos _ _)
    (by unfold centerErrorNum; positivity) x.linear_eq x.value_eq h.1).symm

/-- On a passing cube, the closed inverse comparison is equivalent to outer membership. -/
theorem inverseOuter_iff (h : dyadicCubeGood x.exponent x.data) :
    x.InverseOuter ↔ x.target ∈ dyadicCubeOuter x.exponent x.data := by
  rw [dyadicCubeOuter, dite_eq_left h, ← x.error_eq, ← x.radius_eq]
  exact (mem_inverseBox_rationalTarget_iff x.data x.jacobian x.value x.targetNum
    x.scale x.targetDen (centerRadiusNum x.rank x.exponent) (centerErrorNum x.rank x.exponent)
    (centerScale_pos _ _) (rationalTargetCommonDen_pos _ _)
    (by unfold centerRadiusNum; positivity) (by unfold centerErrorNum; positivity)
    x.linear_eq x.value_eq h.1).symm

/-- On a failing cube, the slab comparison is equivalent to outer membership. -/
theorem slabOuter_iff (hd : 0 < x.dim) (h : ¬ dyadicCubeGood x.exponent x.data) :
    x.SlabOuter ↔ x.target ∈ dyadicCubeOuter x.exponent x.data := by
  rw [dyadicCubeOuter, dite_eq_right h, ← x.error_eq, ← x.radius_eq]
  let N := slabNormalScale x.jacobian x.dim x.scale
  have hD := centerScale_pos x.rank x.exponent
  have hN : 0 < N := slabNormalScale_pos x.jacobian x.dim x.scale hd hD
  have hf : x.data.realValue = fun i : Fin x.dim => (x.value i : ℝ) / (x.scale : ℝ) := by
    funext i
    change (x.data.value i : ℝ) = _
    rw [x.value_eq, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
  have hA : x.data.linear = Matrix.of fun i j : Fin x.dim =>
      (x.jacobian i j : ℚ) / (x.scale : ℚ) := by
    ext i j
    exact x.linear_eq i j
  have hAR : x.data.linear.map (algebraMap ℚ ℝ) = Matrix.of fun i j : Fin x.dim =>
      (x.jacobian i j : ℝ) / (x.scale : ℝ) := by
    ext i j
    change (x.data.linear i j : ℝ) = _
    rw [Matrix.of_apply, x.linear_eq, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
  have hnormal : (fun i : Fin x.dim => (slabNormal x.data.linear i : ℝ)) =
      fun i : Fin x.dim => (x.normal i : ℝ) / (N : ℝ) := by
    funext i
    rw [hA, slabNormal_eq_num_div_scale x.jacobian x.dim x.scale hd hD,
      Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
  dsimp only
  rw [hf, hAR, hnormal]
  symm
  unfold target SlabOuter
  dsimp only [combinedScale, radius, error, matrix, residual]
  simpa only [Rat.cast_div, Rat.cast_intCast, Int.cast_add, Int.cast_one, Int.cast_natCast]
    using (mem_slabBox_rationalTarget_iff (d := x.dim) x.jacobian x.normal x.value x.targetNum
      x.scale x.targetDen N x.boxScale (centerRadiusNum x.rank x.exponent)
      (centerErrorNum x.rank x.exponent) hD (rationalTargetCommonDen_pos _ _) hN
      (by positivity) (by unfold centerRadiusNum; positivity)
      (by unfold centerErrorNum; positivity))

end Sandwich.RationalTargetRecord
