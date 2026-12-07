import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.MomentBank
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.Chart.HasseResources
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.UnaryDepth

/-! # A cubic clock for chart substitution, Thom derivatives and moments -/

namespace RelativizedClasses

open PolynomialSystems

private theorem densePolynomialProductBank_depth_le (q : ℕ) :
    (densePolynomialProductBank q q).depth ≤ 128 * (q + 1) ^ 3 := by
  change 0 + q * ((convolutionSeparated q).depth + 1) ≤ _
  rw [convolutionSeparated_depth]
  nlinarith [Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]

private theorem densePolynomialSumBank_depth_le (q : ℕ) :
    (densePolynomialSumBank q q).depth ≤ 32 * (q + 1) ^ 3 := by
  have h : (densePolynomialLinearOp q false).depth = 2 * q + 10 := by
    change (0 + (1 + (carryAdderSchedule q).depth)) + (1 + 0) = _
    rw [carryAdder_depth]
    omega
  change 0 + q * ((densePolynomialLinearOp q false).depth + 1) ≤ _
  rw [h]
  nlinarith [Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]

private theorem chartSubstitutionSchedule_depth_le (q n base degree : ℕ) :
    (chartSubstitutionSchedule q n base degree).depth ≤ 164 * (q + 1) ^ 3 := by
  have hP := densePolynomialProductBank_depth_le q
  have hS := densePolynomialSumBank_depth_le q
  have hPos : 0 < (q + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos _)
  change (0 + (1 + (densePolynomialProductBank q q).depth)) +
    (1 + (densePolynomialSumBank q q).depth) ≤ _
  omega

private theorem chartHasseNumerator_depth_le (q count base order : ℕ) :
    (chartHasseNumeratorSchedule q count base order).depth ≤ 64 * (q + 1) ^ 3 := by
  rw [chartHasseNumeratorSchedule_depth]
  nlinarith [Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]

private theorem samplingThomTestBank_depth_le (S : LayerSchedule) (q b m n d base : ℕ)
    (raw : ℕ → ℕ → ℕ → ℕ → AddressedGate) (coord : ℕ → ℕ → AddressedGate)
    (parameter : ℕ → AddressedGate) :
    (samplingThomTestBank S q b m n d base raw coord parameter).depth ≤ S.depth + 320 *
      (q + 1) ^ 3 := by
  let count := base ^ (b + 1)
  let C := chartSubstitutionSchedule q n base d
  let D := chartHasseNumeratorSchedule q count base 1
  let T := chartHasseNumeratorSchedule q count base 0
  have hC : C.depth ≤ 164 * (q + 1) ^ 3 := chartSubstitutionSchedule_depth_le q n base d
  have hD : D.depth ≤ 64 * (q + 1) ^ 3 := chartHasseNumerator_depth_le q count base 1
  have hT : T.depth ≤ 64 * (q + 1) ^ 3 := chartHasseNumerator_depth_le q count base 0
  have hPos : 0 < (q + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos _)
  change S.depth + (1 + C.depth) + (1 + D.depth) + (1 + 0) + (1 + T.depth) + (1 + 0) ≤ _
  omega

/-- Independent tests and sparse queries affect the width while the whole
moment frame adds only cubic depth at the shared exponent. -/
theorem chartMomentBank_depth_le (S : LayerSchedule) (q b m n d base : ℕ) :
    (chartMomentBank S q q b m n d base).depth ≤ S.depth + 512 * (q + 1) ^ 3 := by
  let T := samplingThomTestBank S q b m n d base (savedChartAtomGate q base n ((n + 1) *
    (2 ^ q * 2 ^ q)))
    (chartMomentCoordinate q) (chartMomentParameter q n m)
  have hT : T.depth ≤ S.depth + 320 * (q + 1) ^ 3 :=
    samplingThomTestBank_depth_le S q b m n d base _ _ _
  have hP := densePolynomialProductBank_depth_le q
  have hPos : 0 < (q + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos _)
  change T.depth + (1 + (densePolynomialProductBank q q).depth) + (1 + 0) ≤ _
  omega

end RelativizedClasses
