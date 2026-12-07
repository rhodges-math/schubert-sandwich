import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedRem.Guard

/-! # The cleared products and remainder keep the original Sturm rows -/

namespace RelativizedClasses

open PolynomialSystems

private theorem sturmRemainderProductPair_retained (R : LayerSchedule) (q count off : ℕ)
    (a b raw : SturmRowPrefixLayout) (input : Fin R.literalCount → Bool) (k : ℕ) :
    let T := sturmRemainderProductPair R q count off a b raw
    let size := sturmPackedRowWidth q count
    T.contents input T.depth (size + (size + (size + k))) = R.contents input R.depth k := by
  intro T size
  let slot := SturmRowPrefixLayout.packed q count 0
  let C := sturmConstantRowStage R q count raw.denominator
  let P := sturmMultiplyRowStage C q count (a.shifted (size + off)) slot
  have hC := sturmConstantRowStage_retained (S := R) (q := q) (count := count)
    (offset := raw.denominator) input k
  have hP := sturmMultiplyRowStage_retained C q count (a.shifted (size + off)) slot input (size + k)
  have hT := sturmMultiplyRowStage_retained P q count (raw.shifted (size + size))
    (b.shifted (size + (size + off))) input (size + (size + k))
  dsimp only [T, sturmRemainderProductPair]
  exact hT.trans (hP.trans hC)

/-- The remainder-operand schedule preserves the source frame after the three packed rows and
quotient workspace. -/
theorem sturmRemainderOperands_retained (S : LayerSchedule) (q count ec width m n : ℕ)
    (a b : SturmRowPrefixLayout) (input : Fin S.literalCount → Bool) (k : ℕ) :
    let T := sturmRemainderOperands S q count ec width m n a b
    let size := sturmPackedRowWidth q count
    let off := (sturmRowArithmetic q ⟨true, m, n, 0⟩ count ec width).width
    T.contents input T.depth (size + (size + (size + (off + k)))) = S.contents input S.depth k := by
  intro T size off
  let tag : SturmMatrixTag := ⟨true, m, n, 0⟩
  let raw := sturmRawQuotientLayout q
  let R := sturmPrefixedRowArithmetic S q tag count ec width a b
  have hR := sturmCarryAll_retained S (sturmRowArithmetic q tag count ec width)
    (sturmRowPairGate q count a b) input k
  have hT := sturmRemainderProductPair_retained R q count off a b raw input (off + k)
  dsimp only [R, tag, raw, off] at hT hR
  dsimp only [T, sturmRemainderOperands, off]
  exact hT.trans hR

/-- The remainder-difference schedule preserves the source frame after the four packed rows and
quotient workspace. -/
theorem sturmRemainderDifference_retained (S : LayerSchedule) (q count ec width m n : ℕ)
    (a b : SturmRowPrefixLayout) (input : Fin S.literalCount → Bool) (k : ℕ) :
    let T := sturmRemainderDifference S q count ec width m n a b
    let size := sturmPackedRowWidth q count
    let off := (sturmRowArithmetic q ⟨true, m, n, 0⟩ count ec width).width
    T.contents input T.depth ((size + (size + (size + (size + off)))) + k) =
      S.contents input S.depth k := by
  intro T size off
  let A := sturmRemainderOperands S q count ec width m n a b
  let slot := SturmRowPrefixLayout.packed q count 0
  have h := sturmRowDifferenceStage_retained (S := A) (q := q) (count := count)
    (a := slot.shifted size) (b := slot) input (size + (size + (size + (off + k))))
  change T.contents input T.depth (size + (size + (size + (size + (off + k))))) = _ at h
  rw [show size + (size + (size + (size + off))) + k =
    size + (size + (size + (size + (off + k)))) by simp only [Nat.add_assoc]]
  exact h.trans (sturmRemainderOperands_retained S q count ec width m n a b input k)

end RelativizedClasses
