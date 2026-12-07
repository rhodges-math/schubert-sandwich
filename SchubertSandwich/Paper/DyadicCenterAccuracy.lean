import SchubertSandwich.Paper.CubeCenterTable
import SchubertSandwich.Paper.DyadicMapAccuracy
import SchubertSandwich.Paper.AffinePrecision
import SchubertSandwich.Paper.DyadicCubeSets

/-! # Coordinate and distance errors at a signed dyadic cube center -/

namespace Sandwich

open CompactIncidence Complexity CubeCovers DyadicEvaluation Encodings LinearProgramming
  RationalRotations

/-- The same value, Jacobian and marker estimates hold at every signed dyadic center. -/
theorem dyadicCenterData_accurate (z : List Bool) (hz : ValidPermutationTriple z)
    (hb : inputIsBalanced z) (hn : 0 < inputDimension z) (p exponent : ℕ)
    (numerators : Fin (coordinateDimension (inputDimension z)) → ℤ) :
    let point := DataEncode.bitstringEncode (List.ofFn numerators)
    let q := fun i => (numerators i : ℝ) / (2 : ℝ) ^ exponent
    (dyadicCenterData z p exponent point).Approximates
      (schubertCoords (inputPermutation 0 z hz) (inputPermutation 1 z hz)
        (inputPermutation 2 z hz) ((inputIsBalanced_iff z hz).mp hb))
      (schubertBranchMarker (inputPermutation 0 z hz) (inputPermutation 1 z hz)
        (inputPermutation 2 z hz) ((inputIsBalanced_iff z hz).mp hb))
      q (dyadicCubeEvalError p) := by
  intro point q
  let n := inputDimension z
  let d := coordinateDimension n
  let a := cubeEvaluationPrecision n p
  let budget := dyadicPointBitBudget exponent point
  let data := dyadicCenterData z p exponent point
  let F := schubertCoords (inputPermutation 0 z hz) (inputPermutation 1 z hz)
    (inputPermutation 2 z hz) ((inputIsBalanced_iff z hz).mp hb)
  let g := schubertBranchMarker (inputPermutation 0 z hz) (inputPermutation 1 z hz)
    (inputPermutation 2 z hz) ((inputIsBalanced_iff z hz).mp hb)
  let δ : ℝ := ((2 : ℝ) ^ a)⁻¹
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hexp : exponent ≤ budget := le_max_left _ _
  have hval : ‖data.realValue - F q‖ ≤ δ := by
    refine (pi_norm_le_iff_of_nonneg hδ).mpr fun i => ?_
    have h := dyadicCoordinateWords_error z hz hb exponent a numerators 0 i i i
    simp only [finiteJetComponentCode, Fin.val_zero, jetComponent, secondJet_value] at h
    rw [dyadicCoordinateWords_value _ _ _ _ _ _ _ hexp] at h
    simp only [Pi.sub_apply, Real.norm_eq_abs, RationalAffineData.realValue]
    simpa only [data, dyadicCenterData, RationalAffineData.ofIntegerData, cubeCenterDenominator,
      Int.cast_pow, Int.cast_ofNat, dyadicCenterCoordinateNumerator] using h
  have hcol (j : Fin d) : ‖(data.realLinear - fderiv ℝ F q) (Pi.single j 1)‖ ≤ δ := by
    refine (pi_norm_le_iff_of_nonneg hδ).mpr fun i => ?_
    have h := dyadicCoordinateWords_error z hz hb exponent a numerators 1 j j i
    simp only [finiteJetComponentCode, Fin.val_one, jetComponent, secondJet_first] at h
    rw [dyadicCoordinateWords_value _ _ _ _ _ _ _ hexp] at h
    have hlinear : data.realLinear (Pi.single j 1) i = (data.linear i j : ℝ) := by
      rw [RationalAffineData.realLinear_apply]
      simp [Pi.single_apply]
    simp only [sub_apply, Pi.sub_apply, Real.norm_eq_abs]
    rw [hlinear]
    simpa only [data, dyadicCenterData, RationalAffineData.ofIntegerData, cubeCenterDenominator,
      Int.cast_pow, Int.cast_ofNat, dyadicCenterCoordinateNumerator] using h
  have hmarker : |(data.marker : ℝ) - g q| ≤ 4 * n * δ := by
    have h := dyadicMarkerWords_value_error z hz hb exponent a numerators
    rw [dyadicMarkerWords_value _ _ _ _ _ _ hexp] at h
    simpa only [data, dyadicCenterData, RationalAffineData.ofIntegerData, cubeCenterDenominator,
      Int.cast_pow, Int.cast_ofNat, dyadicCenterMarkerNumerator] using h
  have hcenter := cubeCenterErrors_le (p := p) hn _ _ hval hcol
  have htol : (dyadicCubeEvalError p : ℝ) = ((2 : ℝ) ^ (3 * p))⁻¹ := by
    simp only [dyadicCubeEvalError, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat]
  rw [htol]
  refine ⟨?_, ?_, ?_⟩
  · exact (norm_sub_rev ..).trans_le hcenter.1
  · exact (norm_sub_rev ..).trans_le hcenter.2
  · exact (abs_sub_comm ..).trans_le (hmarker.trans (cubeEvaluation_marker_error_le n p))

end Sandwich
