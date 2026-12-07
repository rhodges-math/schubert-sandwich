import SchubertSandwich.PolynomialSystems.Elimination.DiagonalResultant

/-! # Nonvanishing of the determinant for nonzero multiples of diagonal powers -/

namespace PolynomialSystems

open MvPolynomial Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- Scaling each diagonal equation by a nonzero coefficient keeps the chart
specialization of the resultant nonzero. -/
theorem affineResultant_scaled_diagonal_ne_zero (d : ℕ) (c : Fin n → K) (hc : ∀ i, c i ≠ 0) :
    affineResultant (fun i => C (c i) * X i ^ d) d chartLinearCoefficients ≠ 0 := by
  classical
  let I := TruncatedExponent (Fin n) (affineResultantDegree n d)
  let f : Fin n → MvPolynomial (Fin n) K := fun i => C (c i) * X i ^ d
  let s : I → K := fun e => if h : (resultantExcessCoordinates e.val d).Nonempty then
    c (resultantPivot e.val d h) else 1
  have hcol (e : I) : affineResultantColumn f d chartLinearCoefficients e = monomial e.val (s e)
    := by
    by_cases h : (resultantExcessCoordinates e.val d).Nonempty
    · let i := resultantPivot e.val d h
      have he : e.val - Finsupp.single i d + Finsupp.single i d = e.val :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (resultantPivot_degree h))
      rw [affineResultantColumn, dite_eq_left h]
      change monomial (e.val - Finsupp.single i d) 1 * (C (c i) * X i ^ d) =
        monomial e.val (s e)
      rw [← mul_assoc, mul_comm (monomial _ _), C_mul_monomial, mul_one,
        X_pow_eq_monomial, monomial_mul_monomial, he, mul_one]
      simp only [s, dite_eq_left h, i]
    · rw [affineResultantColumn, dite_eq_right h]
      simp [resultantLinear, chartLinearCoefficients, s, h]
  have hmat : affineResultantMatrix f d chartLinearCoefficients = Matrix.diagonal s := by
    ext r e
    rw [affineResultantMatrix, Matrix.of_apply, hcol]
    by_cases h : r = e
    · subst e
      simp
    · have hn : e.val ≠ r.val := fun he => h (Subtype.ext he.symm)
      simp [Matrix.diagonal_apply_ne s h, coeff_monomial, hn]
  change (affineResultantMatrix f d chartLinearCoefficients).det ≠ 0
  rw [hmat, Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro e _
  by_cases h : (resultantExcessCoordinates e.val d).Nonempty
  · simpa only [s, dite_eq_left h] using hc (resultantPivot _ _ h)
  · simp [s, h]

end PolynomialSystems
