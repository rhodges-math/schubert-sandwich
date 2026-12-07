import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.CapacityWords
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Capacity.Renegar

/-! # The fixed Renegar width also fits the preceding chart circuits -/

namespace PolynomialSystems

open RelativizedClasses

private theorem quantifiedVariableCount_take_le (blocks : List RealBlock) (k : ℕ) :
    quantifiedVariableCount (blocks.take k) ≤ quantifiedVariableCount blocks := by
  induction k generalizing blocks with
  | zero => simp only [List.take_zero, quantifiedVariableCount, Nat.zero_le]
  | succ k ih =>
    rcases blocks with _ | ⟨block, blocks⟩
    · simp only [List.take_nil, quantifiedVariableCount, Nat.zero_le]
    · rw [List.take_succ_cons]
      exact Nat.add_le_add_left (ih blocks) block.2

/-- The stage descriptor controls the largest chart grid and all smaller
interpolation grids at the common augmented precision. -/
theorem renegarAugmentedStage_chart_shape_bounds (limit stage : ℕ) (shape : RealQEShape)
    (within : stage ≤ limit) (active : stage < shape.blocks.length) :
    let t := renegarBlockScale shape
    let L := t ^ renegarAugmentedPower stage + 2
    let n := renegarBlockWidthFromRight shape stage
    let b := quantifiedVariableCount (renegarRemainingBlocks shape (stage + 1)) + 1
    let p := renegarAugmentedParameters limit shape stage
    let base := renegarSturmRadix limit shape
    let V := renegarSturmInputWeightSize limit shape
    let a := renegarSturmAddressBudget limit shape
    n + 2 ≤ t ∧ WithinExponent L p.tests ∧ WithinExponent L p.evenDegree ∧
      WithinExponent L p.degree ∧ WithinExponent V (p.weight + 1) ∧
      2 ^ (128 * (samplingDimensionExponent t L + 2)) ≤ base ∧
      V + 512 * (samplingDimensionExponent t L + 1) ≤ a ∧ WithinExponent a (base ^ (n + 2 +
        (b + 2))) := by
  intro t L n b p base V a
  let H := samplingDimensionExponent t L
  let E := renegarAugmentedProjectionExponent limit shape
  have hCount := quantifiedVariableCount_take_le shape.blocks (shape.blocks.length - stage)
  change quantifiedVariableCount (renegarRemainingBlocks shape stage) ≤ _ at hCount
  rw [renegarRemainingBlocks_snoc shape active, quantifiedVariableCount_snoc,
    ← renegarBlockWidthFromRight_eq shape active] at hCount
  have hN : n + 2 ≤ t := by
    change quantifiedVariableCount (renegarRemainingBlocks shape (stage + 1)) + n ≤ _ at hCount
    unfold t renegarBlockScale RealQEShape.geometrySize
    omega
  have hDim : n + 2 + (b + 2) ≤ t + 2 := by
    change quantifiedVariableCount (renegarRemainingBlocks shape (stage + 1)) + n ≤ _ at hCount
    unfold b t renegarBlockScale RealQEShape.geometrySize
    omega
  have caps := renegarAugmentedParameters_shapeCaps limit stage shape
  have tests : WithinExponent L p.tests := caps.1.mono (Nat.le_add_right _ _)
  have degree : WithinExponent L p.degree := caps.2.mono (Nat.le_add_right _ _)
  have evenDegree : WithinExponent L p.evenDegree :=
    ((show WithinExponent 1 2 by decide).mul caps.2.succ).mono (by
      change 1 + (t ^ renegarAugmentedPower stage + 1) ≤ L
      unfold L
      omega)
  have hW := renegarAugmentedParameters_weight_le limit stage shape
  let start := (renegarInitialBlockParameters shape).weight + 1
  have hStart : WithinExponent start.size start := (Nat.lt_size_self _).le
  have hStage : WithinExponent (stage * (E + 1)) (2 ^ (stage * (E + 1))) := le_rfl
  have hWstage : WithinExponent (start.size + stage * (E + 1) + 1) (p.weight + 1) :=
    ((hStart.mul hStage).narrow hW).succ
  have hW' : WithinExponent V (p.weight + 1) := hWstage.mono
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ within) _) _)
  have hE : 512 * (H + 1) ≤ E := renegarAugmentedProjectionExponent_stage limit stage shape within
  have hFactor : 128 * (H + 2) ≤ 512 * (H + 1) := by
    rw [Nat.mul_add 128, Nat.mul_add 512, Nat.mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (by decide)
  have hBase : 2 ^ (128 * (H + 2)) ≤ base :=
    Nat.pow_le_pow_right (by decide) (hFactor.trans hE)
  have hAddress : V + 512 * (H + 1) ≤ a :=
    (Nat.add_le_add_left hE _).trans (Nat.le_add_right _ _)
  have hGrid : WithinExponent a (base ^ (n + 2 + (b + 2))) := by
    have he : E * (t + 2) = E + E * (t + 1) := by
      rw [show t + 2 = 1 + (t + 1) by omega, Nat.mul_add, Nat.mul_one]
    have h : E * (t + 2) ≤ a := he.le.trans (Nat.add_le_add_right (Nat.le_add_left E V) _)
    change WithinExponent a ((2 ^ E) ^ (n + 2 + (b + 2)))
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left E hDim).trans h)
  exact ⟨hN, tests, evenDegree, degree, hW', hBase, hAddress, hGrid⟩

/-- The outer interpolation adds only the two deformation parameters and the
linear-form variables of the current fiber to the base. Its grid still fits
the common augmented Renegar word. -/
theorem renegarAugmentedStage_chart_capacity (limit stage : ℕ) (shape : RealQEShape)
    (within : stage ≤ limit) (active : stage < shape.blocks.length) :
    let t := renegarBlockScale shape
    let L := t ^ renegarAugmentedPower stage + 2
    let n := renegarBlockWidthFromRight shape stage
    let b := quantifiedVariableCount (renegarRemainingBlocks shape (stage + 1)) + 1
    let p := renegarAugmentedParameters limit shape stage
    let base := renegarSturmRadix limit shape
    let q := renegarSturmWordExponent limit shape
    SamplingChartDegreeBounds n p.evenDegree p.degree base ∧
      SamplingChartWordBounds n b p.tests p.evenDegree t L p.weight base q := by
  intro t L n b p base q
  obtain ⟨hN, tests, evenDegree, degree, hW, hBase, hAddress, hGrid⟩ :=
    renegarAugmentedStage_chart_shape_bounds limit stage shape within active
  have hDeg := samplingChartDegreeBounds_of_shape hN evenDegree degree hBase
  exact ⟨hDeg, samplingChartWordBounds_of_shape hDeg.radix hN tests evenDegree hW hAddress
    hGrid le_rfl⟩

/-- A block state described by the stage bounds satisfies the chart degree and arithmetic word
bounds. -/
theorem renegarStage_chartCapacity_describes (limit stage : ℕ) (shape : RealQEShape)
    (within : stage ≤ limit) (active : stage < shape.blocks.length)
    (S : BlockState (renegarRemainingBlocks shape (stage + 1) ++ [renegarBlockFromRight shape
      stage active]))
    (description : (renegarAugmentedParameters limit shape stage).Describes S) :
    let t := renegarBlockScale shape
    let L := t ^ renegarAugmentedPower stage + 2
    let n := (renegarBlockFromRight shape stage active).2
    let b := quantifiedVariableCount (renegarRemainingBlocks shape (stage + 1)) + 1
    let p := renegarAugmentedParameters limit shape stage
    let base := renegarSturmRadix limit shape
    let q := renegarSturmWordExponent limit shape
    SamplingChartDegreeBounds n p.evenDegree p.degree base ∧
      SamplingChartWordBounds n b S.tests p.evenDegree t L p.weight base q := by
  intro t L n b p base q
  have h := renegarAugmentedStage_chart_capacity limit stage shape within active
  change SamplingChartDegreeBounds (renegarBlockWidthFromRight shape stage) p.evenDegree
    p.degree base ∧
    SamplingChartWordBounds (renegarBlockWidthFromRight shape stage) b p.tests p.evenDegree t L
      p.weight base q at h
  rw [renegarBlockWidthFromRight_eq shape active, description.tests_eq] at h
  exact h

/-- The same descriptor supplies the scalar and polynomial hypotheses of
the retained stationary rows and chart packet. -/
theorem renegarAugmentedStage_chart_input_bounds (limit stage : ℕ) (shape : RealQEShape)
    (active : stage < shape.blocks.length)
    (S : BlockState (renegarRemainingBlocks shape (stage + 1) ++ [renegarBlockFromRight shape
      stage active]))
    (description : (renegarAugmentedParameters limit shape stage).Describes S) :
    let t := renegarBlockScale shape
    let L := t ^ renegarAugmentedPower stage + 2
    let n := (renegarBlockFromRight shape stage active).2
    let p := renegarAugmentedParameters limit shape stage
    n + 2 ≤ t ∧ WithinExponent L S.tests ∧ WithinExponent L p.evenDegree ∧
      1 < p.evenDegree ∧ (∀ i, (S.polynomial i).totalDegree ≤ p.evenDegree - 1) ∧
      (∀ i, (S.polynomial i).totalDegree ≤ p.degree) ∧ S.FitsWeight p.weight := by
  intro t L n p
  have hN : n + 2 ≤ t := by
    have hi := renegarBlockWidthFromRight_le shape stage
    rw [renegarBlockWidthFromRight_eq shape active] at hi
    unfold t renegarBlockScale RealQEShape.geometrySize
    omega
  have caps := renegarAugmentedParameters_shapeCaps limit stage shape
  have hTests : WithinExponent L p.tests := caps.1.mono (Nat.le_add_right _ _)
  have hTests' : WithinExponent L S.tests := description.tests_eq ▸ hTests
  have hD : WithinExponent L p.evenDegree :=
    ((show WithinExponent 1 2 by decide).mul caps.2.succ).mono (by
      change 1 + (t ^ renegarAugmentedPower stage + 1) ≤ L
      omega)
  exact ⟨hN, hTests', hD, p.evenDegree_gt_one,
    fun i => (description.degree_le i).trans p.degree_le_evenDegree_sub_one,
    description.degree_le, description.weight⟩

end PolynomialSystems
