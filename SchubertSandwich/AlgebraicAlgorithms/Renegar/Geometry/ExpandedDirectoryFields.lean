import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.ExpandedShape
import SchubertSandwich.AlgebraicAlgorithms.Algebra.UnaryExponentDirectory
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Coefficients.CoefficientImportDirectory

/-! # Directory certificates from the expanded Renegar geometry -/

namespace PolynomialSystems

open Complexity RelativizedClasses

/-- The geometry as a whole remains a unary polynomial-time quantity on the internal shape tape. -/
theorem qeExpandedGeometry_unary (limit : ℕ) :
    UnaryFn (fun packet => (qeExpandedShape limit packet).geometrySize) :=
  ((((qeExpandedVariables_unary limit).add (qeExpandedAtoms_unary limit)).add
    (qeExpandedSyntax_unary limit)).add (qeExpandedDegree_unary limit)).add (UnaryFn.const 1)

/-- Compute the complete dense monomial stride in short binary from the unary variable count. -/
theorem qeExpandedCoefficientCount_directory (limit : ℕ) :
    DirectoryNat (fun x => (qeExpandedShape limit x).coefficientCount) :=
  ((DirectoryNat.ofUnary (qeExpandedDegree_unary limit)).add (DirectoryNat.constant 1)).powUnary
    ((qeExpandedVariables_unary limit).add (UnaryFn.const 1))

/-- Only the logarithm of the atom count is stored beside each Boolean syntax tag. -/
theorem qeExpandedSyntaxLength_directory (limit : ℕ) :
    DirectoryNat (fun x => (qeExpandedShape limit x).formulaSize * (qeExpandedShape limit
      x).nodeStride) := by
  apply (DirectoryNat.ofUnary (qeExpandedSyntax_unary limit)).mul
  apply (DirectoryNat.constant 3).add
  refine ((DirectoryNat.constant 1).max
    (DirectoryNat.ofUnary (qeExpandedAtoms_unary limit)).size).congr fun packet => ?_
  exact (qeBinaryWidth_eq (qeExpandedShape limit packet).atomCount).symm

end PolynomialSystems

namespace RelativizedClasses

open PolynomialSystems Complexity

/-- The Renegar input gate directory consumes the internal shape and the requested modular width. -/
theorem renegarExpandedImportDirectory (limit : ℕ) {q : List Bool → ℕ}
    (hq : UnaryFn q) :
    LayerDirectory (fun packet => renegarCoefficientImportSchedule (qeExpandedShape limit packet)
      (q packet)) :=
  renegarCoefficientImportDirectory hq (DirectoryNat.ofUnary (qeExpandedAtoms_unary limit))
    (qeExpandedCoefficientCount_directory limit) (qeExpandedWidth_directory limit)
    (qeExpandedSyntaxLength_directory limit)

end RelativizedClasses
