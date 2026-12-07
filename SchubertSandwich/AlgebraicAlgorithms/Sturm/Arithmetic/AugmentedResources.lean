import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedArithmetic

/-! # Width and depth of the packed Sturm normalization and quotient stages -/

namespace RelativizedClasses

open PolynomialSystems WithinExponent

private theorem sturmPackedRowWidth_le {q count : ℕ} (hc : count < 2 ^ q) :
    WithinExponent (3 * q) (sturmPackedRowWidth q count) := by
  have hN : WithinExponent q (2 ^ q) := le_rfl
  have hC : WithinExponent q (count + 1) := hc
  exact (hC.mul (hN.mul hN)).mono (by omega)

/-- Normalizing a row adds at most (320(q+1)^3+2) layers. -/
theorem sturmNormalizedRowStage_depth_le (source : LayerSchedule)
    (q count ec width m n j : ℕ) (a b : SturmRowPrefixLayout) :
    (sturmNormalizedRowStage source q count ec width m n j a b).depth ≤ source.depth + (320 *
      (q + 1) ^ 3 + 2) := by
  let T := sturmRowArithmetic q ⟨false, m, n, j⟩ count ec width
  have hT : T.depth ≤ 320 * (q + 1) ^ 3 := sturmRowArithmetic_depth_le q ⟨false, m, n,
    j⟩ count ec width
  change source.depth + (1 + T.depth) + (1 + 0) ≤ _
  omega

/-- Removing a common factor adds at most (768(q+1)^3) layers. -/
theorem sturmRemoveCommonStage_depth_le (source : LayerSchedule)
    (q count ec width m n j : ℕ) (a b : SturmRowPrefixLayout) :
    (sturmRemoveCommonStage source q count ec width m n j a b).depth ≤ source.depth + 768 *
      (q + 1) ^ 3 := by
  let A := sturmNormalizedRowStage source q count ec width m n j a b
  let T := sturmRowArithmetic q ⟨true, m, j, 0⟩ count ec width
  have hA : A.depth ≤ source.depth + (320 * (q + 1) ^ 3 + 2) :=
    sturmNormalizedRowStage_depth_le source q count ec width m n j a b
  have hT : T.depth ≤ 320 * (q + 1) ^ 3 :=
    sturmRowArithmetic_depth_le q ⟨true, m, j, 0⟩ count ec width
  change A.depth + (1 + T.depth) + (1 + (convolutionSeparated q).depth) + (1 + 0) ≤ _
  rw [convolutionSeparated_depth]
  nlinarith [Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]

end RelativizedClasses
