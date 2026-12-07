import SchubertSandwich.SchubertPolynomials.ForMathlib.RootRegular
import SchubertSandwich.SchubertPolynomials.ForMathlib.PositiveDegrees
import SchubertSandwich.SchubertPolynomials.Divided.Exponents
import SchubertSandwich.SchubertPolynomials.Divided.Monomials
import SchubertSandwich.SchubertPolynomials.Divided.Basic
import SchubertSandwich.SchubertPolynomials.Divided.Positive
import SchubertSandwich.SchubertPolynomials.Divided.Naturality
import SchubertSandwich.SchubertPolynomials.Divided.FiniteRelations
import SchubertSandwich.SchubertPolynomials.Divided.FiniteVariables
import SchubertSandwich.SchubertPolynomials.Divided.Relations
import SchubertSandwich.SchubertPolynomials.Divided.Words
import SchubertSandwich.SchubertPolynomials.Divided.FiniteWords
import SchubertSandwich.SchubertPolynomials.Divided.Independence
import SchubertSandwich.SchubertPolynomials.Divided.Unreduced
import SchubertSandwich.SchubertPolynomials.Divided.Multiplication
import SchubertSandwich.SchubertPolynomials.Divided.MonomialStep
import SchubertSandwich.SchubertPolynomials.Divided.Homogeneous
import SchubertSandwich.SchubertPolynomials.Stability.Staircase
import SchubertSandwich.SchubertPolynomials.Stability.Cycle
import SchubertSandwich.SchubertPolynomials.Stability.Construction
import SchubertSandwich.SchubertPolynomials.Stability.Ambient
import SchubertSandwich.SchubertPolynomials.Stability.Extraction
import SchubertSandwich.SchubertPolynomials.Stability.Homogeneous
import SchubertSandwich.SchubertPolynomials.Stability.Duality
import SchubertSandwich.SchubertPolynomials.Stability.Divided
import SchubertSandwich.SchubertPolynomials.Basis.ArtinSpan
import SchubertSandwich.SchubertPolynomials.Basis.ArtinOperators
import SchubertSandwich.SchubertPolynomials.Basis.ArtinSchubert
import SchubertSandwich.SchubertPolynomials.Basis.ArtinMonomials
import SchubertSandwich.SchubertPolynomials.Basis.ArtinCoordinates
import SchubertSandwich.SchubertPolynomials.Basis.DualFamily
import SchubertSandwich.SchubertPolynomials.Basis.FiniteIndices
import SchubertSandwich.SchubertPolynomials.Basis.Finite
import SchubertSandwich.SchubertPolynomials.Basis.Global
import SchubertSandwich.SchubertPolynomials.Basis.Support
import SchubertSandwich.SchubertPolynomials.Basis.Lehmer
import SchubertSandwich.SchubertPolynomials.Products.Constants
import SchubertSandwich.SchubertPolynomials.Products.Forward
import SchubertSandwich.SchubertPolynomials.Products.Degrees
import SchubertSandwich.SchubertPolynomials.Stability.ShiftRelation
import SchubertSandwich.SchubertPolynomials.Stability.RightShift
import SchubertSandwich.SchubertPolynomials.Backward.Witnesses
import SchubertSandwich.SchubertPolynomials.Stability.Simple
import SchubertSandwich.SchubertPolynomials.Stability.LinearOperators
import SchubertSandwich.SchubertPolynomials.Stability.LinearExtraction
import SchubertSandwich.SchubertPolynomials.Stability.MonkCoefficients
import SchubertSandwich.SchubertPolynomials.Stability.Recurrence.TransitionTerms
import SchubertSandwich.SchubertPolynomials.Stability.Recurrence.Transition
import SchubertSandwich.SchubertPolynomials.Stability.Positive
import SchubertSandwich.SchubertPolynomials.Stability.Recurrence.SuffixDegrees
import SchubertSandwich.SchubertPolynomials.Products.RecordBound
import SchubertSandwich.SchubertPolynomials.Coinvariants.SymmetricIdeal
import SchubertSandwich.SchubertPolynomials.Coinvariants.SignedVariables
import SchubertSandwich.SchubertPolynomials.Coinvariants.SymmetricFunctionals
import SchubertSandwich.SchubertPolynomials.Coinvariants.CompleteSymmetric
import SchubertSandwich.SchubertPolynomials.Coinvariants.TriangularRelations
import SchubertSandwich.SchubertPolynomials.Coinvariants.CompleteMonic
import SchubertSandwich.SchubertPolynomials.Coinvariants.ArtinRelations
import SchubertSandwich.SchubertPolynomials.Coinvariants.AscendingRemainder
import SchubertSandwich.SchubertPolynomials.Coinvariants.ArtinRemainder
import SchubertSandwich.SchubertPolynomials.Coinvariants.CoordinateIdeal
import SchubertSandwich.SchubertPolynomials.Coinvariants.FiniteArtinLift
import SchubertSandwich.SchubertPolynomials.Coinvariants.QuotientBasis
import SchubertSandwich.SchubertPolynomials.Coinvariants.LongestProducts
import SchubertSandwich.SchubertPolynomials.Stability.ShiftConstants
import SchubertSandwich.SchubertPolynomials.Stability.ShiftForward
import SchubertSandwich.SchubertPolynomials.Stability.RightShiftIterate
import SchubertSandwich.SchubertPolynomials.Backward.Stabilization
import SchubertSandwich.SchubertPolynomials.Products.FiniteConvolution
import SchubertSandwich.SchubertPolynomials.Products.SignedStructureExpansion
import SchubertSandwich.SchubertPolynomials.Products.ElementaryQuadratic
import SchubertSandwich.SchubertPolynomials.Coinvariants.DivisorEdges
import SchubertSandwich.SchubertPolynomials.Products.SeparatedColumns

/-! # Schubert polynomials and their products

This module imports the whole Schubert polynomials library. It covers divided differences on
`MvPolynomial ℕ+ R`; Schubert polynomials over any commutative ring, their stability and the
fact that they form a basis; Schubert structure constants, with Monk-type coefficients, the
coinvariant algebra, the symmetry under conjugation by `w_0` and Li's shift stability; and
the forward and back stability of a product of two Schubert polynomials, with forward stability
as a paired suffix maximum.

## Main results

* `SchubertPolynomial.schubertBasis`: the Schubert polynomials form a basis of the polynomial
  ring.
* `SchubertPolynomial.structureCoefficients`: the structure constants `c^w_{u,v}`.
* `SchubertPolynomial.structureConst_column`: the two-box column Pieri rule.
* `SchubertPolynomial.spacedCutProduct`: factors at spaced cuts multiply to the polynomial
  of their block sum.
* `SchubertPolynomial.structureConst_eq_signed_path_count`: positive minus negative
  monomial divided-difference paths compute every integer structure constant.
* `SchubertPolynomial.structureConst_conjugate_longest`: `w_0`-symmetry of the structure
  constants.
* `SchubertPolynomial.structureConst_shiftRight`: `c^{1×w}_{1×u,1×v} = c^w_{u,v}` (Li).
* `SchubertPolynomial.schubert_degreeOf_eq_suffixCount`: the degree of `𝔖_w` in `x_i` is
  the suffix non-record count.
* `SchubertPolynomial.productForwardStability_eq_suffixBound`: forward stability of a product is
  the paired suffix maximum.
* `SchubertPolynomial.productBackStability`: backward stability, the least number of right
  shifts from which the product support is stable, and `productBackStability_eq_sSup`.
-/
