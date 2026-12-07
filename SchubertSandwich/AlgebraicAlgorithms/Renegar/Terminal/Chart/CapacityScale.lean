import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.CapacityInput
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.CapacityRenegar

/-! # Common precision after the augmented prefix and its final derivatives -/

namespace PolynomialSystems

open RelativizedClasses

/-- The final derivative bank has one order for each degree from zero through the cap. -/
abbrev RenegarBlockParameters.freeChartTestCount (p : RenegarBlockParameters) : ℕ :=
  p.tests * (p.degree + 1)

/-- One extra shape stage pays for the product of the test count and degree cap. -/
abbrev freeChartShapeSize (t stage : ℕ) : ℕ :=
  t ^ renegarAugmentedPower (stage + 1) + 2

private theorem freeChartDegreeWidthWithin {D L : ℕ} (hD : WithinExponent L D) :
    WithinExponent (2 * L + 3) (D * (D + 1) + 2) := by
  have hTwo : WithinExponent 1 2 := le_rfl
  exact ((hD.mul hD.succ).add hTwo).mono (by omega)

private theorem freeChartAdvanceWeight {W D C E : ℕ} (hC : 1 ≤ C) (hW : W ≤ C)
    (hD : WithinExponent E (D * (D + 1) + 2)) :
    freeChartWeight W D + 1 ≤ C * 2 ^ (E + 1) := by
  have hPower : 0 < 2 ^ E := Nat.two_pow_pos _
  calc
    _ ≤ W * 2 ^ E + 1 * 2 ^ E := Nat.add_le_add (Nat.le_mul_of_pos_right W hPower)
      (by simpa only [Nat.one_mul] using hD)
    _ = (W + 1) * 2 ^ E := (Nat.add_mul W 1 (2 ^ E)).symm
    _ ≤ _ := weight_advance_le_of_le hC hW

/-- The final derivative chart fits one additional stage using the same
arithmetic parameters throughout the prefix. -/
theorem renegarFreeChart_shape_budget (limit stage : ℕ) (shape : RealQEShape) (within : stage
    ≤ limit) :
    let t := renegarBlockScale shape
    let L := freeChartShapeSize t stage
    let p := renegarAugmentedParameters (limit + 1) shape stage
    let E := renegarAugmentedProjectionExponent (limit + 1) shape
    let base := renegarSturmRadix (limit + 1) shape
    let V := renegarSturmInputWeightSize (limit + 1) shape
    let a := renegarSturmAddressBudget (limit + 1) shape
    let start := (renegarInitialBlockParameters shape).weight + 1
    3 ≤ t ∧ WithinExponent L p.freeChartTestCount ∧ WithinExponent L p.evenDegree ∧
      WithinExponent L p.degree ∧
      freeChartWeight p.weight p.degree + 1 ≤ start * 2 ^ ((stage + 1) * (E + 1)) ∧
      WithinExponent V (freeChartWeight p.weight p.degree + 1) ∧
      512 * (samplingDimensionExponent t L + 1) ≤ E ∧
      2 ^ (128 * (samplingDimensionExponent t L + 2)) ≤ base ∧
      V + 512 * (samplingDimensionExponent t L + 1) ≤ a ∧
      WithinExponent a (base ^ 5) := by
  intro t L p E base V a start
  let K := t ^ renegarAugmentedPower stage
  let H := samplingDimensionExponent t L
  have ht : 3 ≤ t := renegarBlockScale_three_le shape
  have htPos : 0 < t := by omega
  have hK : 1 ≤ K := Nat.pow_pos htPos
  have hGap : 2 * K + 1 ≤ L := by
    have hPow : renegarAugmentedPower stage + 1 ≤ renegarAugmentedPower (stage + 1) := by
      rw [renegarAugmentedPower_succ]
      omega
    calc
      _ ≤ 3 * K := by omega
      _ ≤ K * t := by simpa only [Nat.mul_comm 3 K] using Nat.mul_le_mul_left K ht
      _ = t ^ (renegarAugmentedPower stage + 1) := (pow_succ t _).symm
      _ ≤ t ^ renegarAugmentedPower (stage + 1) := Nat.pow_le_pow_right htPos hPow
      _ ≤ L := Nat.le_add_right _ _
  have caps := renegarAugmentedParameters_shapeCaps (limit + 1) stage shape
  have hTests₀ : WithinExponent K p.tests := caps.1
  have hDegree₀ : WithinExponent K p.degree := caps.2
  have hTests : WithinExponent L p.freeChartTestCount := (hTests₀.mul hDegree₀.succ).mono (by omega)
  have hDegree : WithinExponent L p.degree := hDegree₀.mono (by omega)
  have hEven : WithinExponent L p.evenDegree :=
    ((show WithinExponent 1 2 by decide).mul hDegree₀.succ).mono (by omega)
  have hH : 2 * t + L + 4 ≤ H := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
  have hL : L ≤ H := by omega
  have hE : 512 * (H + 1) ≤ E :=
    renegarAugmentedProjectionExponent_stage (limit + 1) (stage + 1) shape (Nat.succ_le_succ within)
  have hMargin : 2 * K + 3 ≤ E := by
    have h₀ : 2 * K + 3 ≤ H + 2 := by omega
    have h₁ : H + 2 ≤ 512 * (H + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add (by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right H (by decide : 1 ≤ 512)) (by decide)
    exact h₀.trans (h₁.trans hE)
  let C := start * 2 ^ (stage * (E + 1))
  have hC : 1 ≤ C := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  have hpW : p.weight ≤ C := renegarAugmentedParameters_weight_le (limit + 1) stage shape
  have hW : freeChartWeight p.weight p.degree + 1 ≤ start * 2 ^ ((stage + 1) * (E + 1)) := by
    have h := freeChartAdvanceWeight hC hpW ((freeChartDegreeWidthWithin hDegree₀).mono hMargin)
    have hScale : C * 2 ^ (E + 1) = start * 2 ^ ((stage + 1) * (E + 1)) := by
      unfold C
      rw [Nat.add_mul stage 1 (E + 1), Nat.one_mul, pow_add (2 : ℕ) (stage * (E + 1)) (E + 1),
        Nat.mul_assoc]
    exact h.trans_eq hScale
  have hStart : WithinExponent start.size start := (Nat.lt_size_self _).le
  have hStage : WithinExponent ((stage + 1) * (E + 1)) (2 ^ ((stage + 1) * (E + 1))) := le_rfl
  have hWV : WithinExponent V (freeChartWeight p.weight p.degree + 1) :=
    ((hStart.mul hStage).narrow hW).mono
      ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ within)) _).trans
        (Nat.le_succ _))
  have hFactor : 128 * (H + 2) ≤ 512 * (H + 1) := by
    rw [Nat.mul_add 128, Nat.mul_add 512, Nat.mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (by decide)
  have hBase : 2 ^ (128 * (H + 2)) ≤ base :=
    Nat.pow_le_pow_right (by decide) (hFactor.trans hE)
  have hAddress : V + 512 * (H + 1) ≤ a :=
    (Nat.add_le_add_left hE _).trans (Nat.le_add_right _ _)
  have hGrid : WithinExponent a (base ^ 5) := by
    change (2 ^ E) ^ 5 ≤ 2 ^ a
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have h : E * (t + 2) = E + E * (t + 1) := by
      rw [show t + 2 = 1 + (t + 1) by omega, Nat.mul_add, Nat.mul_one]
    exact (Nat.mul_le_mul_left E (by omega : 5 ≤ t + 2)).trans
      (h.le.trans (Nat.add_le_add_right (Nat.le_add_left E V) _))
  exact ⟨ht, hTests, hEven, hDegree, hW, hWV, hE, hBase, hAddress, hGrid⟩

end PolynomialSystems
