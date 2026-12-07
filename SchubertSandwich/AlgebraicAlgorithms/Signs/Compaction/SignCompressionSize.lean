import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Construction.SignRowFlags
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.Size

/-! # Width and depth of the physical sign compression circuits -/

namespace PolynomialSystems.Berkowitz

open RelativizedClasses

end PolynomialSystems.Berkowitz

namespace RelativizedClasses

open PolynomialSystems WithinExponent

/-- The one-hot degree mask takes exactly `2*q + 6` layers. -/
theorem parallelDegreeMask_depth (q : ℕ) : (parallelDegreeMask q).depth = 2 * q + 6 := by
  change q + (1 + (0 + (1 + ((0 + (1 + q)) + 2)))) + (1 + 0) = _
  omega

/-- The prefix rank masks use the matrix product, characteristic coefficient and degree mask depths
plus four routing layers. -/
theorem signPrefixRankMasks_depth (q m : ℕ) :
    (signPrefixRankMasks q m).depth =
      (flatMatrixProduct q).depth + (PolynomialSystems.Berkowitz.berkowitzDenseCoefficients
        q m).depth +
        (parallelDegreeMask q).depth + 4 := by
  change 0 + (1 + 0) + (1 + (flatMatrixProduct q).depth) +
    (1 + (PolynomialSystems.Berkowitz.berkowitzDenseCoefficients q m).depth) + (1 +
      (parallelDegreeMask q).depth) = _
  omega

/-- Selecting rank-increasing rows adds `q + 4` layers to the prefix rank masks. -/
theorem signRetainedRows_depth (q m : ℕ) :
    (signRetainedRows q m).depth = (signPrefixRankMasks q m).depth + q + 4 := by
  change (signPrefixRankMasks q m).depth + (1 + 0) + (1 + 0) + (1 + q) + (1 + 0) = _
  omega

/-- Producing the row flags uses the Cramer flag and retained-row depths plus two routing layers. -/
theorem signRowFlags_depth (q m : ℕ) :
    (signRowFlags q m).depth = (signCramerFlags q m).depth + (signRetainedRows q m).depth + 2 := by
  change 0 + (1 + (signCramerFlags q m).depth) + (1 + (signRetainedRows q m).depth) = _
  omega

end RelativizedClasses
