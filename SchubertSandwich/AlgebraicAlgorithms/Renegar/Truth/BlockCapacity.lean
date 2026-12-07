import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.CapacityRenegar
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.Default
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.CircuitChart

/-! # The common Renegar word addresses every truth row of an active block -/

namespace PolynomialSystems

open RelativizedClasses

/-- The common Sturm word exponent accommodates every padded row of the augmented truth fold. -/
theorem renegarAugmentedStage_truthRowCount_le (limit stage : ℕ) (shape : RealQEShape)
    (within : stage ≤ limit) (active : stage < shape.blocks.length) :
    let n := renegarBlockWidthFromRight shape stage
    let p := renegarAugmentedParameters limit shape stage
    samplingTruthFoldRowCount p.tests n p.evenDegree (recoveryChartSlots n p.evenDegree) ≤
      2 ^ renegarSturmWordExponent limit shape := by
  intro n p
  let t := renegarBlockScale shape
  let L := t ^ renegarAugmentedPower stage + 2
  let H := samplingDimensionExponent t L
  obtain ⟨hN, hTests, hDegree, _, _, _, hAddress, _⟩ :=
    renegarAugmentedStage_chart_shape_bounds limit stage shape within active
  have hCharts : WithinExponent (24 * H) (samplingShapeOrdinal p.tests n p.evenDegree).size :=
    (samplingProjection_resourceBounds hN hTests hDegree hDegree).1.narrow
      (Nat.le_mul_of_pos_right _ (by
        change 0 < sampleFactorBound n p.evenDegree + 1 + _
        omega))
  have hFactor : WithinExponent H (sampleFactorBound n p.evenDegree) :=
    (projectionDimension_exponent hN hDegree).1
  have hH : 2 * t + L + 4 ≤ H := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
  have hThree : WithinExponent H 3 := (WithinExponent.self H).narrow (by omega)
  have hSlots : WithinExponent H (recoveryChartSlots n p.evenDegree) := max_le hThree hFactor
  change _ + 512 * (H + 1) ≤ renegarSturmAddressBudget limit shape at hAddress
  have hQ : 24 * H + H ≤ renegarSturmWordExponent limit shape := by
    change 24 * H + H ≤ 6 * renegarSturmAddressBudget limit shape + 9
    omega
  exact (hCharts.mul hSlots).mono hQ

end PolynomialSystems
