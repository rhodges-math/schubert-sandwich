import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.DerivRows.Core
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.DerivRows.Product
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedArithmetic

/-! # Multiply the derivative row by an addressed test row -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ

/-- Differentiate the first row and multiply by the second, keeping the source after both
packets. -/
def sturmDerivativeTimesRowStage (source : LayerSchedule) (q count : ℕ)
    (left right : SturmRowPrefixLayout) : LayerSchedule :=
  let D := sturmDerivativeRowStage source q count left
  sturmMultiplyRowStage D q count (SturmRowPrefixLayout.packed q count 0)
    (right.shifted (sturmPackedRowWidth q count))

/-- The combined stage forming a symbolic derivative times a row has a polynomial-time directory. -/
theorem sturmDerivativeTimesRowStage_directory {source : List Bool → LayerSchedule} {q count
    : List Bool → ℕ}
    {left right : List Bool → SturmRowPrefixLayout} (hs : LayerDirectory source) (hq : UnaryFn q)
    (hc : DirectoryNat count) (hl : SturmRowPrefixLayout.Directory left)
      (hr : SturmRowPrefixLayout.Directory right) :
    LayerDirectory (fun x => sturmDerivativeTimesRowStage (source x) (q x) (count x) (left x)
      (right x)) := by
  let n := DirectoryNat.twoPow hq
  let width := (hc.add (.constant 1)).mul (n.mul n)
  exact sturmMultiplyRowStage_directory (sturmDerivativeRowStage_directory hs hq hc hl) hq hc
    (SturmRowPrefixLayout.Directory.packed hq hc (.constant 0)) (hr.shifted width)

/-- The derivative-times-row stage preserves the original source registers behind the output. -/
theorem sturmDerivativeTimesRowStage_retained (source : LayerSchedule) (q count : ℕ)
    (left right : SturmRowPrefixLayout) (input : Fin source.literalCount → Bool) (k : ℕ) :
    let S := sturmDerivativeTimesRowStage source q count left right
    let offset := sturmPackedRowWidth q count
    S.contents input S.depth (offset + (offset + k)) = source.contents input source.depth k := by
  intro S offset
  exact (sturmMultiplyRowStage_retained (sturmDerivativeRowStage source q count left) q count
    (SturmRowPrefixLayout.packed q count 0) (right.shifted offset) input (offset + k)).trans
      (sturmDerivativeRowStage_retained source q count left input k)

/-- Given valid packed inputs and a fitting numerator degree, the output layout reads the exact
derivative-times-row product. -/
theorem sturmDerivativeTimesRowStage_reads {source : LayerSchedule} {q base count vars : ℕ}
    {left right : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (input : Fin source.literalCount → Bool) (hN : 1 < 2 ^ q) (hc : count < 2 ^ q)
    (hp : left.Reads q base count (source.contents input source.depth) p)
    (hr : right.Reads q base count (source.contents input source.depth) r)
    (hpDegree : p.numerator.natDegree < count) :
    let S := sturmDerivativeTimesRowStage source q count left right
    (SturmRowPrefixLayout.packed q count 0).Reads q base count (S.contents input S.depth)
      (p.derivative.mul r) := by
  intro S
  let D := sturmDerivativeRowStage source q count left
  let P := SturmRowPrefixLayout.packed q count 0
  let offset := sturmPackedRowWidth q count
  have hpD : P.Reads q base count (D.contents input D.depth) p.derivative :=
    sturmDerivativeRowStage_reads input hp hpDegree
  have hrD : (right.shifted offset).Reads q base count (D.contents input D.depth) r :=
    hr.shifted (sturmDerivativeRowStage_retained source q count left input)
  exact sturmMultiplyRowStage_reads (source := D) input hN hc hpD hrD

end RelativizedClasses
