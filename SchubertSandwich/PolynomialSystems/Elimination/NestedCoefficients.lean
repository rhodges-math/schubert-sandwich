import SchubertSandwich.PolynomialSystems.Elimination.NestedCoefficientReadout

/-! # Reading the two deformation coefficients over any coefficient ring -/

namespace PolynomialSystems

open MvPolynomial

variable {σ K : Type*} [CommRing K]

/-- Read one pair of parameter coefficients, leaving the other variables intact. -/
noncomputable def nestedCoefficient (p : MvPolynomial σ (Polynomial (Polynomial K))) (k j : ℕ) :
    MvPolynomial σ K :=
  ∑ e ∈ p.support, monomial e (((p.coeff e).coeff k).coeff j)

/-- A nested coefficient is read at the same monomial exponent in both polynomials. -/
@[simp] theorem coeff_nestedCoefficient (p : MvPolynomial σ (Polynomial (Polynomial K)))
    (k j : ℕ) (e : σ →₀ ℕ) :
    (nestedCoefficient p k j).coeff e = ((p.coeff e).coeff k).coeff j := by
  classical
  rw [nestedCoefficient, coeff_sum]
  by_cases he : e ∈ p.support
  · rw [Finset.sum_eq_single_of_mem e he]
    · simp only [coeff_monomial, ite_true]
    · intro i _ hi
      rw [coeff_monomial, ite_eq_right hi]
  · have he₀ : p.coeff e = 0 := notMem_support_iff.mp he
    rw [he₀, Polynomial.coeff_zero, Polynomial.coeff_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : i ≠ e := fun h => he (h ▸ hi)
    rw [coeff_monomial, ite_eq_right hne]

/-- Coefficient extraction commutes with a map of the underlying ring. -/
theorem map_nestedCoefficient {L : Type*} [CommRing L] (f : K →+* L)
    (p : MvPolynomial σ (Polynomial (Polynomial K))) (k j : ℕ) :
    map f (nestedCoefficient p k j) =
      nestedCoefficient (map (Polynomial.mapRingHom (Polynomial.mapRingHom f)) p) k j := by
  apply MvPolynomial.ext
  intro e
  rw [coeff_map, coeff_nestedCoefficient, coeff_nestedCoefficient, coeff_map]
  change f (((p.coeff e).coeff k).coeff j) =
    (((p.coeff e).map (Polynomial.mapRingHom f)).coeff k).coeff j
  rw [Polynomial.coeff_map]
  change _ = (((p.coeff e).coeff k).map f).coeff j
  rw [Polynomial.coeff_map]

/-- The coefficient support can only shrink under nested coefficient extraction. -/
theorem support_nestedCoefficient_subset (p : MvPolynomial σ (Polynomial (Polynomial K))) (k j :
  ℕ) :
    (nestedCoefficient p k j).support ⊆ p.support := by
  intro e he
  by_contra he'
  apply mem_support_iff.mp he
  rw [coeff_nestedCoefficient, notMem_support_iff.mp he', Polynomial.coeff_zero,
    Polynomial.coeff_zero]

/-- The normalized specializations are exactly the specified coefficient readout. -/
theorem nestedCoefficient_eq_specialize {K : Type*} [Field K]
    {p q : MvPolynomial σ (Polynomial (Polynomial K))} {r : MvPolynomial σ (Polynomial K)}
    {k j : ℕ} (hp : p = C (Polynomial.X ^ k) * q)
    (hq : map (Polynomial.evalRingHom 0) q = C (Polynomial.X ^ j) * r) :
    nestedCoefficient p k j = specializePolynomial 0 r := by
  apply MvPolynomial.ext
  intro e
  rw [coeff_nestedCoefficient]
  exact coeff_nested_order_eq hp hq e

end PolynomialSystems
