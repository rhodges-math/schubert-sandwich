import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Integer.GridCoefficients
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.DivisionDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.Directory

/-! # The coefficient interpolation circuit's compact directory -/

namespace RelativizedClasses

open Complexity

/-- The numerator and denominator determinant banks use fixed-radix addresses. -/
theorem integerGridCoefficientDirectory {q count width : List Bool → ℕ}
    (hq : UnaryFn q) (hc : DirectoryNat count) (hw : DirectoryNat width) :
    LayerDirectory (fun x => integerGridCoefficientSchedule (q x) (count x) (width x)) := by
  let n := DirectoryNat.twoPow hq
  let D := PolynomialSystems.Berkowitz.berkowitzDeterminantDirectory hq hc
  let P := parallelDivisionDirectory hq hw
  apply (D.replicate (hc.add (DirectoryNat.constant 1))).routeInto (P.replicate hc)
  intro shape layer wire hs _ hi
  let w := n.comp hs
  let stageWidth := P.width.comp hs
  let widthDet := D.width.comp hs
  let slot := hi.div stageWidth
  let bit := hi.mod stageWidth
  exact .branch (bit.lt w) (.copy ((slot.mul widthDet).add bit))
    (.branch (bit.lt ((DirectoryNat.constant 2).mul w))
      (.copy (((hc.comp hs).mul widthDet).add (bit.sub w))) (DirectoryGate.constant false))

end RelativizedClasses
