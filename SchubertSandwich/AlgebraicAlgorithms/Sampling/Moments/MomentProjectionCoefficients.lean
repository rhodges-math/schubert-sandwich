import SchubertSandwich.PolynomialSystems.Elimination.ResultantProjectedRoots
import SchubertSandwich.PolynomialSystems.Elimination.SeparatingProjection

/-! # Coefficients of the linear-form projection along the moment direction -/

namespace PolynomialSystems

open MvPolynomial

variable {σ R : Type*} [Fintype σ] [CommRing R]

private theorem projectToUnivariate_monomial (u : σ → R)
    (e : Option σ →₀ ℕ) (a : R) :
    projectToUnivariate u (monomial e a) =
      Polynomial.C (a * ∏ i : σ, (u i) ^ e (some i)) * Polynomial.X ^ e none := by
  classical
  unfold projectToUnivariate
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option]
  simp only [Polynomial.algebraMap_eq, projectiveLift_none, projectiveLift_some]
  rw [map_mul, map_prod]
  simp only [map_pow]
  ring

/-- A coefficient of the projection sums the contributions with matching
degree in the distinguished coordinate. -/
theorem coeff_projectToUnivariate (u : σ → R) (p : MvPolynomial (Option σ) R) (j : ℕ) :
    (projectToUnivariate u p).coeff j =
      ∑ e ∈ p.support, if e none = j then p.coeff e * ∏ i : σ, (u i) ^ e (some i) else 0 := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro e _
  rw [projectToUnivariate_monomial, Polynomial.coeff_C_mul_X_pow]
  by_cases h : e none = j
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (fun he => h he.symm), ite_eq_right h]

/-- The scalar factor of a moment-curve substitution is one power with a
weighted sum of the tail exponents. -/
theorem momentDirection_prod {n : ℕ} (a : ℕ) (e : Option (Fin n) →₀ ℕ) :
    (∏ i : Fin n, (momentDirection (K := R) a i) ^ e (some i)) =
      (a : R) ^ (∑ i : Fin n, i.val * e (some i)) := by
  simp only [momentDirection, ← pow_mul, Finset.prod_pow_eq_pow_sum]

end PolynomialSystems
