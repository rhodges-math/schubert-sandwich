import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.Stationary
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.CapacityProj

/-! # A common radix contains all degrees used in the chart packet -/

namespace PolynomialSystems

open RelativizedClasses

/-- The same radix covers both the flat stationary input and the substantially
larger unpadded determinant. -/
structure SamplingChartDegreeBounds (n d B base : ℕ) : Prop where
  radix : 1 < base
  atom : B < base
  row : d + 1 < base
  stationarity : samplingFlatStationarityDegree n d < base
  perturbation : samplingGradientDegree n d < base
  truncation : affineResultantDegree (n + 1) (sampleEquationDegree n d) < base
  outerOrder : resultantMatrixBound (n + 1) (sampleEquationDegree n d) < base
  innerOrder : resultantMatrixBound (n + 1) (sampleEquationDegree n d) * (2 * (n + 2)) < base
  liftOrder : sampleFactorBound n d < base
  determinant : resultantMatrixBound (n + 1) (sampleEquationDegree n d) *
    (samplingFlatStationarityDegree n d + 1) < base
  chart : sampleBaseDegreeBound n d B + sampleFactorBound n d < base

/-- The stationarity gradient degree bound is at most the flattened stationarity degree bound. -/
theorem samplingGradientDegree_le_flat (n d : ℕ) :
    samplingGradientDegree n d ≤ samplingFlatStationarityDegree n d := by
  unfold samplingGradientDegree samplingFlatStationarityDegree
  rw [show 1 + (n + 1) = n + 2 by omega, Nat.mul_comm (2 * d) (n + 2)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))

/-- The dimension, degree exponents and radix imply the degree bounds for the chart computations. -/
theorem samplingChartDegreeBounds_of_shape {n d t L B base : ℕ}
    (hn : n + 2 ≤ t) (hd : WithinExponent L d) (hB : WithinExponent L B)
    (hBase : 2 ^ (128 * (samplingDimensionExponent t L + 2)) ≤ base) :
    SamplingChartDegreeBounds n d B base := by
  let H := samplingDimensionExponent t L
  let N := resultantMatrixBound (n + 1) (sampleEquationDegree n d)
  let F := sampleFactorBound n d
  let J := samplingFlatStationarityDegree n d
  have hH : 2 * t + L + 4 ≤ H := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
  have hL : L ≤ H := by omega
  have hPos : 0 < 128 * (H + 2) := by omega
  have hRadix := (Nat.one_lt_pow hPos.ne' (by decide : 1 < (2 : ℕ))).trans_le hBase
  have inRadix {x k : ℕ} (h : WithinExponent k x) (hk : k ≤ 5 * H + 8) : x < base := by
    exact h.trans_lt ((Nat.pow_lt_pow_right (by decide) (by omega : k < 128 * (H +
      2))).trans_le hBase)
  have hTwo : WithinExponent 1 2 := le_rfl
  have hN : WithinExponent H N := (projectionDimension_exponent hn hd).2
  have hF : WithinExponent H F := (projectionDimension_exponent hn hd).1
  have hSpatial : WithinExponent H (n + 2) := (WithinExponent.self H).narrow (by omega)
  have hJ : WithinExponent (2 * H + 2) J := (hSpatial.mul (hTwo.mul (hd.mono hL).succ)).mono
    (by omega)
  have hTrunc : affineResultantDegree (n + 1) (sampleEquationDegree n d) ≤ N := by
    let T := affineResultantDegree (n + 1) (sampleEquationDegree n d)
    change T ≤ (T + 1) ^ (n + 1)
    have h : 1 ≤ n + 1 := Nat.succ_pos n
    exact (Nat.le_succ T).trans (by
      simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos T) h)
  have hChart : WithinExponent (3 * H + 2) (sampleBaseDegreeBound n d B + F) :=
    ((hN.mul (hSpatial.mul (hTwo.mul (hB.mono hL)))).add hF).mono (by omega)
  have hInner : WithinExponent (2 * H + 1) (N * (2 * (n + 2))) :=
    (hN.mul (hTwo.mul hSpatial)).mono (by omega)
  have hDet : WithinExponent (3 * H + 3) (N * (J + 1)) :=
    (hN.mul hJ.succ).mono (by omega)
  exact ⟨hRadix, inRadix hB (by omega), inRadix hd.succ (by omega), inRadix hJ (by omega),
    (samplingGradientDegree_le_flat n d).trans_lt (inRadix hJ (by omega)),
    inRadix (hN.narrow hTrunc) (by omega), inRadix hN (by omega), inRadix hInner (by omega),
    inRadix hF (by omega), inRadix hDet (by omega), inRadix hChart (by omega)⟩

end PolynomialSystems
