import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.GramCapacityShape
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.CapacityRenegar

/-! # The original Gram circuit at the same augmented Renegar precision -/

namespace PolynomialSystems

open RelativizedClasses

/-- The chart's shared descriptor and larger grid also certify every original
Gram projection at this stage. -/
theorem renegarStage_gramCapacity (limit stage : ℕ) (shape : RealQEShape)
    (within : stage ≤ limit) (active : stage < shape.blocks.length) :
    let t := renegarBlockScale shape
    let L := t ^ renegarAugmentedPower stage + 2
    let n := (renegarBlockFromRight shape stage active).2
    let b := quantifiedVariableCount (renegarRemainingBlocks shape (stage + 1)) + 1
    let p := renegarAugmentedParameters limit shape stage
    let base := renegarSturmRadix limit shape
    let q := renegarSturmWordExponent limit shape
    SamplingOriginalGramCapacity n b p.evenDegree t L p.degree p.weight base q := by
  intro t L n b p base q
  let a := renegarSturmAddressBudget limit shape
  have h := renegarAugmentedStage_chart_shape_bounds limit stage shape within active
  dsimp only at h
  rw [renegarBlockWidthFromRight_eq shape active] at h
  obtain ⟨hN, tests, evenDegree, degree, hW, hBase, hAddress, hGrid⟩ := h
  have hSmall : WithinExponent a (base ^ (b + 1)) :=
    hGrid.narrow (Nat.pow_le_pow_right ((Nat.two_pow_pos _).trans_le hBase) (by omega))
  exact samplingOriginalGramCapacity_of_shape hN tests evenDegree degree hW hBase hAddress hSmall
    (le_rfl : 6 * a + 9 ≤ q)

end PolynomialSystems
