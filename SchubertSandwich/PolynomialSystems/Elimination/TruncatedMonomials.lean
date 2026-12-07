import SchubertSandwich.PolynomialSystems.Indices

/-! # Coefficient expansion on a total-degree truncation -/

namespace PolynomialSystems

open MvPolynomial

variable {R σ : Type*} [CommSemiring R] [Fintype σ]

/-- A polynomial of bounded degree is the sum of its coefficients times the monomials in
the degree truncation. -/
theorem eq_sum_truncated_monomials (p : MvPolynomial σ R) {m : ℕ} (hp : p.totalDegree ≤ m) :
    (∑ e : TruncatedExponent σ m, monomial e.val (p.coeff e.val)) = p := by
  classical
  ext e
  rw [coeff_sum]
  by_cases he : e.sum (fun _ a => a) ≤ m
  · rw [Finset.sum_eq_single (⟨e, he⟩ : TruncatedExponent σ m)]
    · simp
    · intro r _ hr
      have hne : r.val ≠ e := fun h => hr (Subtype.ext h)
      simp [coeff_monomial, hne]
    · simp
  · have hcoeff : p.coeff e = 0 := by
      by_contra hc
      exact he ((le_totalDegree (mem_support_iff.mpr hc)).trans hp)
    rw [hcoeff]
    exact Finset.sum_eq_zero fun r _ => by
      have hne : r.val ≠ e := fun h => he (h ▸ r.property)
      simp [coeff_monomial, hne]

/-- Evaluation on a total-degree truncation is a dot product of coefficients and monomials. -/
theorem eval_sum_truncated_monomial (p : MvPolynomial σ R) {m : ℕ}
    (hp : p.totalDegree ≤ m) (x : σ → R) :
    (∑ e : TruncatedExponent σ m, p.coeff e.val * aeval x (monomial e.val 1)) = aeval x p := by
  have he := congrArg (fun r : MvPolynomial σ R => aeval x r) (eq_sum_truncated_monomials p hp)
  simpa [map_sum, aeval_monomial] using he

end PolynomialSystems
