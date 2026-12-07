import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.ReadLocalLayout
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.ReadPivots
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedResources
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Symbolic.ScaledBounds

/-! # Width and depth of the addressed Sturm coefficient circuits -/

namespace RelativizedClasses

open PolynomialSystems WithinExponent PolynomialSystems.Berkowitz

private theorem siteLinearWidth (q : ℕ) :
    (densePolynomialLinearOp q true).width ≤ 2 ^ (3 * q + 4) := by
  have hN : WithinExponent q (2 ^ q) := le_rfl
  change WithinExponent (3 * q + 4)
    (max (max (2 * (2 ^ q * 2 ^ q)) (2 ^ q * (wordSubtractSchedule q).width)) (2 ^ q * 2 ^ q))
  exact max_le
    (max_le (((show WithinExponent 1 2 by decide).mul (hN.mul hN)).mono (by omega))
      ((hN.mul (subtractWidth_le q)).mono (by omega))) ((hN.mul hN).mono (by omega))

/-- Negating a row adds exactly `2 * q + 14` layers to the source schedule. -/
theorem sturmSiteNegatedRow_depth (S : LayerSchedule) (q count : ℕ) (a : SturmRowPrefixLayout) :
    (sturmSiteNegatedRow S q count a).depth = S.depth + (2 * q + 14) := by
  change S.depth + (1 + (0 + (1 + (wordSubtractSchedule q).depth) + (1 + 0))) + (1 + 0) = _
  rw [wordSubtractSchedule_depth]
  omega

/-- The pivot schedule fits in the maximum of the source width and `2^(10 * q + 6)` registers. -/
theorem sturmSitePivotSchedule_width_le (S : LayerSchedule) {q count ec width m n j : ℕ}
    (hc : count ≤ 2 ^ q) (he : ec + 1 ≤ 2 ^ q) (common zero : Bool) (a b : SturmRowPrefixLayout) :
    (sturmSitePivotSchedule S q count ec width m n j common zero a b).width ≤ max S.width (2 ^
      (10 * q + 6)) := by
  let T := polynomialDeterminantSchedule q (symbolicSturmSize m n j) ec width
  have hT : T.width ≤ 2 ^ (10 * q + 6) := polynomialDeterminantSchedule_width_le he
  have hN : WithinExponent q (2 ^ q) := le_rfl
  have hInputs : (2 * count) * (2 ^ q * 2 ^ q) ≤ 2 ^ (10 * q + 6) :=
    (((show WithinExponent 1 2 by decide).mul hc).mul (hN.mul hN)).mono (by omega)
  have hPad : 2 ^ q * 2 ^ q ≤ 2 ^ (10 * q + 6) :=
    (hN.mul hN).mono (by omega)
  change max (max S.width (max ((2 * count) * (2 ^ q * 2 ^ q)) T.width)) (2 ^ q * 2 ^ q) ≤ _
  exact max_le (max_le (le_max_left _ _) ((max_le hInputs hT).trans (le_max_right _ _)))
    (hPad.trans (le_max_right _ _))

/-- The pivot schedule adds at most `256 * (q + 1)^3 + 3` layers. -/
theorem sturmSitePivotSchedule_depth_le (S : LayerSchedule) (q count ec width m n j : ℕ)
    (common zero : Bool) (a b : SturmRowPrefixLayout) :
    (sturmSitePivotSchedule S q count ec width m n j common zero a b).depth ≤
      S.depth + (256 * (q + 1) ^ 3 + 3) := by
  let T := polynomialDeterminantSchedule q (symbolicSturmSize m n j) ec width
  have hT : T.depth ≤ 256 * (q + 1) ^ 3 := polynomialDeterminantSchedule_depth_le q _ ec width
  change S.depth + (1 + (0 + (1 + T.depth))) + (1 + 0) ≤ _
  omega

/-- The local Sturm test adds at most `1200 * (q + 1)^3` layers. -/
theorem sturmSiteLocalSchedule_depth_le (S : LayerSchedule) (q count ec width m n u v w : ℕ)
    (a b : SturmRowPrefixLayout) :
    (sturmSiteLocalSchedule S q count ec width m n u v w a b).depth ≤
      S.depth + 1200 * (q + 1) ^ 3 := by
  let stride := sturmPackedRowWidth q count
  let U := sturmNormalizedRowStage S q count ec width m n u a b
  let V := sturmNormalizedRowStage U q count ec width m n v (a.shifted stride) (b.shifted stride)
  let left := SturmRowPrefixLayout.packed q count 0
  let right := SturmRowPrefixLayout.packed q count stride
  let C := sturmSiteNegatedRow V q count right
  have hU : U.depth ≤ S.depth + (320 * (q + 1) ^ 3 + 2) :=
    sturmNormalizedRowStage_depth_le S q count ec width m n u a b
  have hV : V.depth ≤ U.depth + (320 * (q + 1) ^ 3 + 2) :=
    sturmNormalizedRowStage_depth_le U q count ec width m n v (a.shifted stride) (b.shifted stride)
  have hC : C.depth = V.depth + (2 * q + 14) := sturmSiteNegatedRow_depth V q count right
  have hBase : q + 1 ≤ (q + 1) ^ 3 := by nlinarith [Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]
  change (if v ≤ u then sturmSiteScaledRemainder C q count ec width u v w left right
    else sturmSiteCoefficientSign C q w left).depth ≤ _
  by_cases hv : v ≤ u
  · rw [ite_eq_left hv]
    let T := sturmScaledArithmetic q ⟨true, u, v, 0⟩ count ec width w
    have hT : T.depth ≤ 448 * (q + 1) ^ 3 :=
      sturmScaledArithmetic_depth_le q ⟨true, u, v, 0⟩ count ec width w
    change C.depth + (1 + T.depth) ≤ _
    omega
  · rw [ite_eq_right hv]
    have hT : (convolutionSeparated q).depth ≤ 448 * (q + 1) ^ 3 := by
      rw [convolutionSeparated_depth]
      nlinarith [Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]
    change C.depth + (1 + (convolutionSeparated q).depth) ≤ _
    omega

end RelativizedClasses
