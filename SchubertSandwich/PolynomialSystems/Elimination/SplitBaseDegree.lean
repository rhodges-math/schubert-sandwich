import SchubertSandwich.PolynomialSystems.Elimination.SplitBlockPolynomial
import SchubertSandwich.PolynomialSystems.Elimination.CoefficientDegreeOperations

/-! # Degree in the base variables after splitting a block -/

namespace PolynomialSystems

open MvPolynomial

private theorem degree_ringHom_le {R K σ : Type*} [CommRing R] [CommRing K]
    (D : DegreeMeasure K) (F : MvPolynomial σ R →+* K)
    (hC : ∀ r, D.degree (F (C r)) = 0) (hX : ∀ i, D.degree (F (X i)) ≤ 1)
    (p : MvPolynomial σ R) : D.degree (F p) ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply D.degree_sum_le
  intro e he
  rw [monomial_eq, Finsupp.prod, map_mul, map_prod]
  apply (D.degree_mul _ _).trans
  rw [hC, Nat.zero_add]
  apply (D.degree_prod_le _ _ e (fun i _ => ?_)).trans (le_totalDegree he)
  rw [map_pow]
  exact (D.degree_pow _ _).trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (e i) (hX
    i))

/-- Splitting the variables preserves the input cap on base-coordinate degrees. -/
theorem splitBlockPolynomial_baseDegree_le {b n w : ℕ} (e : Fin w ≃ Fin n ⊕ Fin b)
    (p : MvPolynomial (Fin w) ℤ) :
    (mvTotalDegreeMeasure (Fin b) ℤ).mvCoeffDegree (splitBlockPolynomial e p) ≤ p.totalDegree := by
  let D := mvTotalDegreeMeasure (Fin b) ℤ
  apply degree_ringHom_le (D.mvCoefficients (Fin n))
  · intro r
    change D.mvCoeffDegree (sumRingEquiv ℤ (Fin n) (Fin b) (rename e (C r))) = 0
    rw [rename_C, sumRingEquiv_C]
    exact Nat.eq_zero_of_le_zero ((D.mvCoeffDegree_const_le _).trans (totalDegree_C r).le)
  · intro i
    change D.mvCoeffDegree (sumRingEquiv ℤ (Fin n) (Fin b) (rename e (X i))) ≤ 1
    rw [rename_X]
    rcases e i with j | j
    · rw [sumRingEquiv_X_inl, D.mvCoeffDegree_X]
      exact Nat.zero_le _
    · rw [sumRingEquiv_X_inr]
      exact (D.mvCoeffDegree_const_le _).trans (totalDegree_X j).le

end PolynomialSystems
