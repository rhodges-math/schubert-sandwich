import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Total degree under a change of coefficient ring -/

namespace PolynomialSystems

open MvPolynomial

/-- A coefficient map can remove terms and cannot introduce monomials. -/
theorem totalDegree_map_le {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial σ R) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

end PolynomialSystems
