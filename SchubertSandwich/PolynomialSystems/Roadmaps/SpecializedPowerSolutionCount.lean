import SchubertSandwich.PolynomialSystems.Roadmaps.QuantitativeQuotient
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Finite fibers under specialization of monic power relations -/

namespace PolynomialSystems

open Set MvPolynomial Finset

variable {R K σ : Type*} [CommRing R] [Field K] [Fintype σ]

omit [Fintype σ] in
private theorem totalDegree_map_le (f : R →+* K) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  classical
  rw [totalDegree, totalDegree]
  exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)

end PolynomialSystems
