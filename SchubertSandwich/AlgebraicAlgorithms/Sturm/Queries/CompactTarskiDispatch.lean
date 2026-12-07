import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.CompactTarskiWordFit
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.DegreeDispatchDirectory

/-! # The width of a Tarski answer is independent of the degree tags -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- Read the requested bit from the compact word, repeating its most significant bit for sign
extension. -/
abbrev compactTarskiBit (e bit : ℕ) : ℕ := min bit (2 ^ e - 1)

end RelativizedClasses
