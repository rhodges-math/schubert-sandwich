import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.DispatchAddressRead
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.DispatchOrdinalLayout
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.DispatchRead

/-! # Exact physical augmented coefficient words from one site ordinal -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ
private abbrev D (vars : ℕ) := mvTotalDegreeMeasure (Fin vars) ℤ
private noncomputable abbrev M (vars : ℕ) := intMagnitudeMeasure.mvCoefficients (Fin vars)

end RelativizedClasses
