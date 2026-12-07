import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernarySturm
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernaryBounds
import SchubertSandwich.PolynomialSystems.Elimination.CoefficientDegreeMeasure
import SchubertSandwich.PolynomialSystems.Elimination.CoefficientMagnitudeMeasure

/-! # Coefficient degree and magnitude of the symbolic sparse products -/

namespace PolynomialSystems

variable {K : Type*} [CommRing K] {m D : ℕ}

/-- Projection coefficients of a sparse moment have at most two input degrees per occupied slot. -/
theorem sparseSturmPolynomial_baseDegree_le (measure : DegreeMeasure K)
    (tests : Fin m → Polynomial K) (query : SparseSturmQuery m D)
    (B : ℕ) (hDegree : ∀ i, measure.polyCoeffDegree (tests i) ≤ B) :
    measure.polyCoeffDegree (sparseSturmPolynomial tests query) ≤ sparseSturmSupport D *
      (2 * B) := by
  let E := sparseSturmQueryEquiv m D
  rw [← E.apply_symm_apply query, sparseSturmPolynomial_eq_slotProduct]
  exact sparseTernaryQueryProduct_degree_le measure.polyCoefficients tests (E.symm query) hDegree

/-- A common weight bound is raised to at most twice the number of sparse slots. -/
theorem sparseSturmPolynomial_weight_le (measure : MagnitudeMeasure K)
    (tests : Fin m → Polynomial K) (query : SparseSturmQuery m D)
    (A : ℕ) (hA : 1 ≤ A) (hWeight : ∀ i, measure.polyCoefficients.weight (tests i) ≤ A) :
    measure.polyCoefficients.weight (sparseSturmPolynomial tests query) ≤ A ^ (2 *
      sparseSturmSupport D) := by
  let E := sparseSturmQueryEquiv m D
  rw [← E.apply_symm_apply query, sparseSturmPolynomial_eq_slotProduct]
  exact sparseTernaryQueryProduct_weight_le measure.polyCoefficients tests (E.symm query) hA hWeight

end PolynomialSystems
