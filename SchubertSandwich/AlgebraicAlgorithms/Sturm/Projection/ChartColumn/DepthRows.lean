import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedPreparedRows
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedResources
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Gradient.GramBankResources

/-! # Depth bounds for the seven prepared symbolic Sturm rows -/

namespace RelativizedClasses

open PolynomialSystems PolynomialSystems.Berkowitz

private theorem sturmDerivativeRowStage_depth_le (S : LayerSchedule) (q count : ℕ)
    (a : SturmRowPrefixLayout) :
    (sturmDerivativeRowStage S q count a).depth ≤ S.depth + 64 * (q + 1) ^ 3 := by
  have h : 1 + (productSchedule q).depth + 1 ≤ 64 * (q + 1) ^ 3 := by
    rw [productSchedule_depth]
    nlinarith [Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]
  change S.depth + (1 + (productSchedule q).depth) + (1 + 0) ≤ _
  omega

private theorem sturmMultiplyRowStage_depth_le (S : LayerSchedule) (q count : ℕ)
    (a b : SturmRowPrefixLayout) :
    (sturmMultiplyRowStage S q count a b).depth ≤ S.depth + 192 * (q + 1) ^ 3 := by
  have h : 1 + (polynomialMatrixProductSchedule q 0 0 0).depth + 1 ≤ 192 * (q + 1) ^ 3 := by
    rw [gramPolynomialProduct_depth]
    nlinarith [Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]
  change S.depth + (1 + (polynomialMatrixProductSchedule q 0 0 0).depth) + (1 + 0) ≤ _
  omega

private theorem sturmRowDifferenceStage_depth_le (S : LayerSchedule) (q count : ℕ)
    (a b : SturmRowPrefixLayout) :
    (sturmRowDifferenceStage S q count a b).depth ≤ S.depth + 32 * (q + 1) ^ 3 := by
  have h : 1 + (wordSubtractSchedule q).depth + 3 ≤ 32 * (q + 1) ^ 3 := by
    rw [wordSubtractSchedule_depth]
    nlinarith [Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]
  change S.depth + (1 + ((0 + (1 + (wordSubtractSchedule q).depth)) + (1 + 0))) + (1 + 0) ≤ _
  omega

private theorem sturmRemainderProductPair_depth_le (R : LayerSchedule) (q count offset : ℕ)
    (a b raw : SturmRowPrefixLayout) :
    (sturmRemainderProductPair R q count offset a b raw).depth ≤ R.depth + 1 + 384 *
      (q + 1) ^ 3 := by
  let size := sturmPackedRowWidth q count
  let slot := SturmRowPrefixLayout.packed q count 0
  let C := sturmConstantRowStage R q count raw.denominator
  let P := sturmMultiplyRowStage C q count (a.shifted (size + offset)) slot
  let T := sturmMultiplyRowStage P q count (raw.shifted (size + size)) (b.shifted (size +
    (size + offset)))
  have hC : C.depth = R.depth + 1 := rfl
  have hP : P.depth ≤ C.depth + 192 * (q + 1) ^ 3 := sturmMultiplyRowStage_depth_le _ _ _ _ _
  have hT : T.depth ≤ P.depth + 192 * (q + 1) ^ 3 := sturmMultiplyRowStage_depth_le _ _ _ _ _
  change T.depth ≤ _
  omega

/-- Including the tagged quotient and the guard, the final remainder costs cubic depth. -/
theorem sturmGuardedRemainderStage_depth_le (S : LayerSchedule) (q count ec width m n : ℕ)
    (zeroDividend : Bool) (a b : SturmRowPrefixLayout) :
    (sturmGuardedRemainderStage S q count ec width m n zeroDividend a b).depth ≤
      S.depth + 768 * (q + 1) ^ 3 := by
  let size := sturmPackedRowWidth q count
  let slot := SturmRowPrefixLayout.packed q count 0
  let tag : SturmMatrixTag := ⟨true, m, n, 0⟩
  let core := sturmRowArithmetic q tag count ec width
  let R := sturmPrefixedRowArithmetic S q tag count ec width a b
  let P := sturmRemainderOperands S q count ec width m n a b
  let T := sturmRemainderDifference S q count ec width m n a b
  have hCore : core.depth ≤ 320 * (q + 1) ^ 3 := sturmRowArithmetic_depth_le q tag count ec width
  have hR : R.depth = S.depth + (1 + core.depth) := rfl
  have hP : P.depth ≤ R.depth + 1 + 384 * (q + 1) ^ 3 :=
    sturmRemainderProductPair_depth_le R q count core.width a b (sturmRawQuotientLayout q)
  have hT : T.depth ≤ P.depth + 32 * (q + 1) ^ 3 :=
    sturmRowDifferenceStage_depth_le P q count (slot.shifted size) slot
  have hPos : 0 < (q + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos _)
  change T.depth + (1 + 0) ≤ _
  omega

private theorem sturmTarskiFirstFrame_depth_le (S : LayerSchedule) (q count ec width : ℕ)
    (tags : SymbolicSturmRow.TarskiTags) (a derivative b : SturmRowPrefixLayout) :
    (sturmTarskiFirstFrame S q count ec width tags a derivative b).depth ≤
      S.depth + 1536 * (q + 1) ^ 3 := by
  let A := sturmRemoveCommonStage S q count ec width tags.rootDegree tags.derivativeDegree
    tags.repeatedDegree
    a derivative
  let b' := b.shifted (sturmPackedRowWidth q count)
  let packed := SturmRowPrefixLayout.packed q count 0
  let T := sturmRemoveCommonStage A q count ec width tags.squarefreeDegree tags.testDegree
    tags.commonDegree packed b'
  have hA : A.depth ≤ S.depth + 768 * (q + 1) ^ 3 := sturmRemoveCommonStage_depth_le _ _ _
    _ _ _ _ _ _ _
  have hT : T.depth ≤ A.depth + 768 * (q + 1) ^ 3 := sturmRemoveCommonStage_depth_le _ _ _
    _ _ _ _ _ _ _
  change T.depth ≤ _
  omega

private theorem sturmDerivativeTimesRowStage_depth_le (S : LayerSchedule) (q count : ℕ)
    (a b : SturmRowPrefixLayout) :
    (sturmDerivativeTimesRowStage S q count a b).depth ≤ S.depth + 256 * (q + 1) ^ 3 := by
  let D := sturmDerivativeRowStage S q count a
  let packed := SturmRowPrefixLayout.packed q count 0
  let T := sturmMultiplyRowStage D q count packed (b.shifted (sturmPackedRowWidth q count))
  have hD : D.depth ≤ S.depth + 64 * (q + 1) ^ 3 := sturmDerivativeRowStage_depth_le S q count a
  have hT : T.depth ≤ D.depth + 192 * (q + 1) ^ 3 := sturmMultiplyRowStage_depth_le _ _ _ _ _
  change T.depth ≤ _
  omega

/-- All retained rows share one cubic depth bound at the arithmetic exponent. -/
theorem sturmPreparedRowsStage_depth_le (S : LayerSchedule) (q count ec width : ℕ)
    (tags : SymbolicSturmRow.TarskiTags) (a b : SturmRowPrefixLayout) :
    (sturmPreparedRowsStage S q count ec width tags a b).depth ≤ S.depth + 2624 * (q + 1) ^ 3 := by
  let size := sturmPackedRowWidth q count
  let slot := SturmRowPrefixLayout.packed q count 0
  let D := sturmDerivativeRowStage S q count a
  let F := sturmTarskiFirstFrame D q count ec width tags (a.shifted size) slot (b.shifted size)
  let U := sturmDerivativeTimesRowStage F q count slot (b.shifted (size + (size + size)))
  let T := sturmGuardedRemainderStage U q count ec width tags.dividendDegree tags.firstDegree
    tags.dividendZero
    slot (slot.shifted (size + size))
  have hD : D.depth ≤ S.depth + 64 * (q + 1) ^ 3 := sturmDerivativeRowStage_depth_le S q count a
  have hF : F.depth ≤ D.depth + 1536 * (q + 1) ^ 3 := sturmTarskiFirstFrame_depth_le _ _ _
    _ _ _ _ _ _
  have hU : U.depth ≤ F.depth + 256 * (q + 1) ^ 3 := sturmDerivativeTimesRowStage_depth_le _ _ _ _ _
  have hT : T.depth ≤ U.depth + 768 * (q + 1) ^ 3 := sturmGuardedRemainderStage_depth_le _ _
    _ _ _ _ _ _ _ _
  change T.depth ≤ _
  omega

end RelativizedClasses
