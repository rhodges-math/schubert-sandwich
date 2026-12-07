import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedRawQuotient
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Construction.ConstantRow
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.DerivRows.ProductLayout
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Construction.RowDifference

/-! # Pack the two products in the cleared Sturm remainder -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Multiply the unscaled quotient by the divisor and the dividend by the clearing divisor. -/
def sturmRemainderProductPair (R : LayerSchedule) (q count offset : ℕ)
    (a b raw : SturmRowPrefixLayout) : LayerSchedule :=
  let size := sturmPackedRowWidth q count
  let slot := SturmRowPrefixLayout.packed q count 0
  let C := sturmConstantRowStage R q count raw.denominator
  let P := sturmMultiplyRowStage C q count (a.shifted (size + offset)) slot
  let T := sturmMultiplyRowStage P q count (raw.shifted (size + size)) (b.shifted (size +
    (size + offset)))
  { T with literalCount := R.literalCount, literalCount_le := T.literalCount_le }

/-- The two product rows hold the triangular quotient times the divisor and
the clearing divisor times the original dividend. -/
def sturmRemainderOperands (S : LayerSchedule) (q count ec width m n : ℕ)
    (a b : SturmRowPrefixLayout) : LayerSchedule :=
  let tag : SturmMatrixTag := ⟨true, m, n, 0⟩
  let raw := sturmRawQuotientLayout q
  let off := (sturmRowArithmetic q tag count ec width).width
  let R := sturmPrefixedRowArithmetic S q tag count ec width a b
  sturmRemainderProductPair R q count off a b raw

/-- The circuit that prepares the two operands of the remainder difference has a polynomial-time
directory. -/
theorem sturmRemainderOperands_directory {S : List Bool → LayerSchedule}
    {q count ec width m n : List Bool → ℕ} {a b : List Bool → SturmRowPrefixLayout}
    (hS : LayerDirectory S) (hq : UnaryFn q) (hc : DirectoryNat count) (he : DirectoryNat ec)
    (hw : DirectoryNat width) (hm : DirectoryNat m) (hn : DirectoryNat n)
    (ha : SturmRowPrefixLayout.Directory a) (hb : SturmRowPrefixLayout.Directory b) :
    LayerDirectory (fun x => sturmRemainderOperands (S x) (q x) (count x) (ec x) (width x)
      (m x) (n x) (a x) (b x)) := by
  let tag (x : List Bool) : SturmMatrixTag := ⟨true, m x, n x, 0⟩
  have hTrue : FPPred (fun x => (tag x).quotient = true) :=
    (FPPred.const True).of_iff (fun _ => by simp [tag])
  let raw := sturmRawQuotientLayout_directory hq
  let off := (sturmRowArithmeticDirectory (t := tag) hq hTrue hm hn (.constant 0) hc he hw).width
  let N := DirectoryNat.twoPow hq
  let size := (hc.add (.constant 1)).mul (N.mul N)
  let slot := SturmRowPrefixLayout.Directory.packed hq hc (.constant 0)
  let A := sturmPrefixedRowArithmeticDirectory (tag := tag) hS hq hTrue hm hn (.constant 0)
    hc he hw ha hb
  let C := sturmConstantRowStage_directory A hq hc raw.denominator
  let P := sturmMultiplyRowStage_directory C hq hc (ha.shifted (size.add off)) slot
  exact sturmMultiplyRowStage_directory P hq hc (raw.shifted (size.add size))
    (hb.shifted (size.add (size.add off)))

/-- Subtract the two cleared numerator rows and keep the dividend's cleared denominator. -/
def sturmRemainderDifference (S : LayerSchedule) (q count ec width m n : ℕ)
    (a b : SturmRowPrefixLayout) : LayerSchedule :=
  let slot := SturmRowPrefixLayout.packed q count 0
  let A := sturmRemainderOperands S q count ec width m n a b
  sturmRowDifferenceStage A q count (slot.shifted (sturmPackedRowWidth q count)) slot

/-- The circuit that forms the remainder difference has a polynomial-time directory. -/
theorem sturmRemainderDifference_directory {S : List Bool → LayerSchedule}
    {q count ec width m n : List Bool → ℕ} {a b : List Bool → SturmRowPrefixLayout}
    (hS : LayerDirectory S) (hq : UnaryFn q) (hc : DirectoryNat count) (he : DirectoryNat ec)
    (hw : DirectoryNat width) (hm : DirectoryNat m) (hn : DirectoryNat n)
    (ha : SturmRowPrefixLayout.Directory a) (hb : SturmRowPrefixLayout.Directory b) :
    LayerDirectory (fun x => sturmRemainderDifference (S x) (q x) (count x) (ec x) (width x)
      (m x) (n x) (a x) (b x)) := by
  let A := sturmRemainderOperands_directory hS hq hc he hw hm hn ha hb
  let N := DirectoryNat.twoPow hq
  let size := (hc.add (.constant 1)).mul (N.mul N)
  let slot := SturmRowPrefixLayout.Directory.packed hq hc (.constant 0)
  exact sturmRowDifferenceStage_directory A hq hc (slot.shifted size) slot

end RelativizedClasses
