import SchubertSandwich.AlgebraicAlgorithms.Algebra.Augmented.ProjectionDirectory
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Augmented.BlockWeight
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.BlockParametersAgreement

/-! # Numeric descriptors of the augmented Renegar projection -/

namespace PolynomialSystems

open RelativizedClasses Complexity

namespace RenegarBlockParameters

/-- Retain the connected-component tests and every bounded Sturm column. -/
def advanceAugmented (source : RenegarBlockParameters) (fiberWidth exponent : ℕ)
    : RenegarBlockParameters :=
  ⟨(samplingProjectionOrdinal source.tests fiberWidth source.evenDegree).size +
      (sparseProjectionOrdinal source.tests fiberWidth source.evenDegree).size,
    samplingAugmentedBaseDegree fiberWidth source.evenDegree source.degree,
    (source.weight + 1) * 2 ^ exponent⟩

/-- A block descriptor directory advances using unary fiber dimension and growth exponent. -/
theorem HasDirectory.advanceAugmented {source : List Bool → RenegarBlockParameters}
    (directory : HasDirectory source) {fiberWidth exponent : List Bool → ℕ}
    (fiber : UnaryFn fiberWidth) (growth : UnaryFn exponent) :
    HasDirectory (fun packet => (source packet).advanceAugmented (fiberWidth packet)
      (exponent packet)) :=
  ⟨(DirectoryNat.samplingProjectionOrdinal_size directory.1 fiber directory.evenDegree).add
      (DirectoryNat.sparseProjectionOrdinal_size directory.1 fiber directory.evenDegree),
    DirectoryNat.samplingAugmentedBaseDegree_field fiber directory.evenDegree directory.2.1,
    (directory.2.2.add (DirectoryNat.constant 1)).mul (DirectoryNat.twoPow growth)⟩

/-- Apply the exact symbolic projection at the descriptor's even degree. -/
noncomputable def projectAugmented (p : RenegarBlockParameters) {blocks : List RealBlock}
    {block : RealBlock}
    (S : BlockState (blocks ++ [block])) (description : p.Describes S) : BlockState blocks :=
  S.eliminateLastAugmented p.evenDegree p.evenDegree_gt_one p.evenDegree_even
    (fun i => (description.degree_le i).trans p.degree_le_evenDegree_sub_one)

/-- The augmented descriptor bounds the degree, weight and number of tests after projection. -/
theorem advanceAugmented_describes (p : RenegarBlockParameters) {blocks : List RealBlock}
    {block : RealBlock}
    (S : BlockState (blocks ++ [block])) (description : p.Describes S)
    {s L E : ℕ} (dimension : block.2 + 2 ≤ s)
    (tests : WithinExponent L p.tests) (degree : WithinExponent L p.evenDegree)
    (weightBudget : samplingAugmentedWeightExponent s L ≤ E) :
    (p.advanceAugmented block.2 E).Describes (p.projectAugmented S description) := by
  refine ⟨?_, ?_, ?_⟩
  · change (samplingProjectionOrdinal p.tests block.2 p.evenDegree).size +
        (sparseProjectionOrdinal p.tests block.2 p.evenDegree).size =
      (samplingProjectionOrdinal S.tests block.2 p.evenDegree).size +
        (sparseProjectionOrdinal S.tests block.2 p.evenDegree).size
    rw [description.tests_eq]
  · intro i
    exact S.eliminateLastAugmented_degree_le _ p.evenDegree_gt_one p.evenDegree_even
      (fun j => (description.degree_le j).trans p.degree_le_evenDegree_sub_one) _
        description.degree_le i
  · have tests' : WithinExponent L S.tests := description.tests_eq ▸ tests
    intro i
    have h := S.eliminateLastAugmented_fitsWeight p.evenDegree p.evenDegree_gt_one p.evenDegree_even
      (fun j => (description.degree_le j).trans p.degree_le_evenDegree_sub_one)
      dimension tests' degree description.weight i
    exact h.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) weightBudget))

/-- Adding the auxiliary projection tests preserves the quantified truth at each retained value. -/
theorem projectAugmented_holds (p : RenegarBlockParameters) {blocks : List RealBlock}
    {block : RealBlock}
    (S : BlockState (blocks ++ [block])) (description : p.Describes S) (x : ℝ) :
    quantifyRealBlocks blocks (p.projectAugmented S description).truth x =
      quantifyRealBlocks (blocks ++ [block]) S.truth x :=
  S.eliminateLastAugmented_holds p.evenDegree p.evenDegree_gt_one p.evenDegree_even
    (fun i => (description.degree_le i).trans p.degree_le_evenDegree_sub_one) x

end RenegarBlockParameters

end PolynomialSystems
