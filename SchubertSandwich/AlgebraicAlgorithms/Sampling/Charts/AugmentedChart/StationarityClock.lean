import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Schedule.Retaining
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Gradient.GramBankResources
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.UnaryDepth

/-! # The stationarity clock does not depend on the register caps -/

namespace RelativizedClasses

private theorem stationaritySchedule_depth_le (source : LayerSchedule) (q slots cols first base
    count width : ℕ)
    (active : ℕ → Bool) :
    (stationaritySchedule source q slots cols first base count width active).depth ≤
      source.depth + 512 * (q + 1) ^ 3 := by
  let R := stationarityRowsSource q slots
  let U := stationaritySquaresWorker q slots
  let V := stationarityRowsGradientWorker q slots cols first base count
  let W := stationarityRowsGramWorker q slots cols active
  let M := polynomialMatrixProductSchedule q (slots + 1) cols (slots + 1)
  let A := densePolynomialLinearOp q false
  let D := polynomialDeterminantSchedule q (slots + 1) count width
  have hU : U.depth = q * (7 + 2 * (q * (2 * q + 9))) + q * (2 * q + 11) + 2 :=
    gramPolynomialProduct_depth q 0 0
  obtain ⟨_, _, hV, _⟩ := stationarityGradientBank_resource R q (slots + 1) cols count base first
  change V.depth = 0 + (q * (2 * q + 9) + 5) at hV
  have hA : A.depth = 2 * q + 10 := by
    change (0 + (1 + (carryAdderSchedule q).depth)) + (1 + 0) = _
    rw [carryAdder_depth]
    omega
  have hW : W.depth = 0 + (q * (7 + 2 * (q * (2 * q + 9))) + q * (2 * q + 11) + 2 * q + 15) := by
    change ((0 + (1 + M.depth)) + (1 + A.depth)) + (1 + 0) = _
    rw [hA, gramPolynomialProduct_depth]
    omega
  have hD := polynomialDeterminantSchedule_depth_le q (slots + 1) count width
  change D.depth ≤ 256 * (q + 1) ^ 3 at hD
  let Z := stationarityAfterDeterminant source q slots cols first base count width active
  change (stationaritySumBank Z q 0 count (parallelDivisionSchedule q width).width D.width).depth
    ≤ _
  rw [stationaritySumBank_depth]
  change source.depth + (1 + U.depth) + (1 + V.depth) + (1 + W.depth) +
    (1 + D.depth) + (2 * q + 11) ≤ _
  rw [hU, hV, hW]
  nlinarith only [hD, Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]

/-- Both carrying routes preserve a cubic bound without inspecting the
numerical parameters that affect only register addresses. -/
theorem stationarityScheduleRetaining_depth_le (source : LayerSchedule)
    (q slots cols first base count width sideBase extra : ℕ) (active : ℕ → Bool) :
    (stationarityScheduleRetaining source q slots cols first base count width sideBase extra
      active).depth ≤
      source.depth + 514 * (q + 1) ^ 3 := by
  let R := stationarityRowsSource q slots
  let T := stationaritySchedule R q slots cols first base count width active
  have hT := stationaritySchedule_depth_le R q slots cols first base count width active
  change T.depth ≤ 0 + 512 * (q + 1) ^ 3 at hT
  have hPos : 0 < (q + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos _)
  change source.depth + (1 + T.depth) + (1 + 0) ≤ _
  omega

end RelativizedClasses
