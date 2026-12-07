import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.CapacityInterpolation
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.GramCapacityShape
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.ChartColumn.Bounds

/-! # Original Gram and sparse projection capacity for the final chart -/

namespace PolynomialSystems

open RelativizedClasses

/-- The final chart's common radix and word length cover both original Gram
coefficients and the flattened inputs of all sparse Sturm columns. -/
theorem renegarFreeChart_projection_capacity (limit stage : ℕ) (shape : RealQEShape)
    (within : stage ≤ limit) :
    let t := renegarBlockScale shape
    let L := freeChartShapeSize t stage
    let p := renegarAugmentedParameters (limit + 1) shape stage
    let base := renegarSturmRadix (limit + 1) shape
    let q := renegarSturmWordExponent (limit + 1) shape
    SamplingOriginalGramCapacity 1 0 p.evenDegree t L p.degree
      (freeChartWeight p.weight p.degree) base q ∧
      2 ^ samplingTarskiAddressExponent 1 p.evenDegree +
        samplingSturmInputDegree 1 p.evenDegree p.degree < base := by
  intro t L p base q
  let a := renegarSturmAddressBudget (limit + 1) shape
  obtain ⟨ht, hm, hd, hD, _, hW, _, hBase, hAddress, hGrid⟩ :=
    renegarFreeChart_shape_budget limit stage shape within
  have hb : 0 < base := (Nat.two_pow_pos _).trans_le hBase
  have hSmall : WithinExponent a (base ^ (0 + 1)) :=
    hGrid.narrow (Nat.pow_le_pow_right hb (by decide))
  exact ⟨samplingOriginalGramCapacity_of_shape ht hm hd hD hW hBase hAddress hSmall
      (le_rfl : 6 * a + 9 ≤ q),
    samplingSturmFlatDegree_lt ht hm hd hD hW hBase⟩

/-- The derivative bank supplies the precise rank-one shape, degree and weight
required by the projection circuits. -/
theorem renegarFreeChart_projection_input_bounds (limit stage : ℕ) (shape : RealQEShape)
    (within : stage ≤ limit) (S : BlockState [])
    (description : (renegarAugmentedParameters (limit + 1) shape stage).Describes S) :
    let t := renegarBlockScale shape
    let L := freeChartShapeSize t stage
    let p := renegarAugmentedParameters (limit + 1) shape stage
    let g := S.freeChartIntegerTests p.degree
    3 ≤ t ∧ WithinExponent L (S.tests * (p.degree + 1)) ∧ WithinExponent L p.evenDegree ∧
      1 < p.evenDegree ∧ (∀ i, (g i).totalDegree ≤ p.evenDegree - 1) ∧
      (∀ i, (g i).totalDegree ≤ p.degree) ∧
      (∀ i, (intMagnitudeMeasure.mvCoefficients (Fin 1)).weight (g i) ≤ 2 ^ freeChartWeight
        p.weight p.degree) := by
  intro t L p g
  obtain ⟨ht, hm, hd, _, _, _, _, _, _, _⟩ := renegarFreeChart_shape_budget limit stage shape within
  have hTests : WithinExponent L (S.tests * (p.degree + 1)) := by
    change WithinExponent L (p.tests * (p.degree + 1)) at hm
    exact description.tests_eq ▸ hm
  have hDegree (i : Fin (S.tests * (p.degree + 1))) : (g i).totalDegree ≤ p.degree :=
    S.freeChartIntegerTests_degree_le description.degree_le i
  exact ⟨ht, hTests, hd, p.evenDegree_gt_one, fun i => (hDegree i).trans
    p.degree_le_evenDegree_sub_one,
    hDegree, S.freeChartIntegerTests_weight_le description.degree_le description.weight⟩

end PolynomialSystems
