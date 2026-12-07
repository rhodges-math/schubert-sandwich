import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.Chart.HasseCoefficients

/-! # Degree bounds for the parameter and base digits of a chart -/

namespace PolynomialSystems

open MvPolynomial

/-- Flattening adds the parameter exponent to the total degree of a base monomial. -/
theorem flattenUnivariate_support_sum {b : ℕ} (p : Polynomial (MvPolynomial (Fin b) ℤ))
    (j : ℕ) {e : Fin b →₀ ℕ} (h : e ∈ (p.coeff j).support) :
    j + e.sum (fun _ k => k) ≤ (flattenUnivariate b p).totalDegree := by
  have hLift : e.cons j ∈ (flattenUnivariate b p).support := by
    apply mem_support_iff.mpr
    rw [flattenUnivariate_coeff]
    exact mem_support_iff.mp h
  have hBound := le_totalDegree hLift
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ] at hBound
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact hBound

/-- The degree in the parameter and every coefficient's total degree fit the flattened bound. -/
theorem flattenUnivariate_degree_bounds {b : ℕ} (p : Polynomial (MvPolynomial (Fin b) ℤ)) :
    p.natDegree ≤ (flattenUnivariate b p).totalDegree ∧
      ∀ j, (p.coeff j).totalDegree ≤ (flattenUnivariate b p).totalDegree := by
  constructor
  · by_cases hp : p = 0
    · simp [hp]
    · have hc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
      have hSupport : (p.coeff p.natDegree).support.Nonempty := support_nonempty.mpr hc
      obtain ⟨_, he⟩ := hSupport
      exact (Nat.le_add_right _ _).trans (flattenUnivariate_support_sum p _ he)
  · intro j
    apply Finset.sup_le
    intro e he
    exact (Nat.le_add_left _ _).trans (flattenUnivariate_support_sum p j he)

end PolynomialSystems
