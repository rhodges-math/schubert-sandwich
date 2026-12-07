import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.CapacityInput
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.Input

/-! # The integer coefficient bank and real final chart use the same tests -/

namespace PolynomialSystems

open MvPolynomial Polynomial

/-- Real specialization of the integer derivative tests gives the exact
polynomials used by chart coverage. -/
theorem BlockState.freeChartIntegerTests_map (S : BlockState []) (D : ℕ)
    (i : Fin (S.tests * (D + 1))) :
    map (Int.castRingHom ℝ) (S.freeChartIntegerTests D i) = S.freeChartTests D i := by
  ext e
  simp only [BlockState.freeChartIntegerTests, BlockState.freeChartTests, MvPolynomial.coeff_map,
    coeff_uniqueAlgEquiv_symm, Polynomial.coeff_map]

/-- At rank one, the input bank's radix encoding is the derivative polynomial itself. -/
theorem BlockState.freeChartIntegerTests_radix (S : BlockState []) (D base : ℕ)
    (i : Fin (S.tests * (D + 1))) :
    radixPolynomial base (S.freeChartIntegerTests D i) = S.freeProjectionDerivatives D i := by
  rw [radixPolynomial_uniqueAlgEquiv]
  exact (uniqueAlgEquiv ℤ (Fin 1)).apply_symm_apply _

end PolynomialSystems
