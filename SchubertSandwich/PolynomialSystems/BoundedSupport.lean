import SchubertSandwich.PolynomialSystems.Indices

/-! # Bounded monomial support

A truncated polynomial with vanishing excess coefficients is supported in the coordinate
exponent box. That box has a finite monomial basis of the expected cardinality.
-/

namespace PolynomialSystems

variable {R σ : Type*} [CommSemiring R]

/-- Vanishing excess coefficients restrict a truncated polynomial to bounded exponents. -/
theorem bounded_support_of_coeff_zero {p : MvPolynomial σ R} {D : σ → ℕ} {m : ℕ}
    (htruncated : p ∈ MvPolynomial.restrictTotalDegree σ R m)
    (hzero : ∀ exponent : ExcessExponent σ D m, p.coeff exponent.1.1 = 0) :
    p ∈ MvPolynomial.restrictSupport R {exponent : σ →₀ ℕ | ∀ i, exponent i < D i} := by
  have hsupport : (↑p.support : Set (σ →₀ ℕ)) ⊆
      {exponent | exponent.sum (fun _ value => value) ≤ m} :=
    (MvPolynomial.mem_restrictSupport_iff R).mp htruncated
  apply (MvPolynomial.mem_restrictSupport_iff R).mpr
  intro exponent hexponent i
  by_contra hsmall
  have hlarge : D i ≤ exponent i := Nat.not_lt.mp hsmall
  exact (MvPolynomial.mem_support_iff.mp hexponent)
    (hzero ⟨⟨exponent, hsupport hexponent⟩, i, hlarge⟩)

/-- Coordinatewise bounded support lies below the corresponding total-degree bound. -/
theorem bounded_support_le_degree [Fintype σ] (D : σ → ℕ) :
    MvPolynomial.restrictSupport R {exponent : σ →₀ ℕ | ∀ i, exponent i < D i} ≤
      MvPolynomial.restrictTotalDegree σ R (exponentBoxDegree D) :=
  MvPolynomial.restrictSupport_mono R fun exponent hexponent =>
    boundedExponent_sum_le ⟨exponent, hexponent⟩

/-- Polynomials with coordinatewise bounded exponents form a finitely generated module. -/
theorem finite_bounded_support [Fintype σ] [DecidableEq σ] (D : σ → ℕ) :
    Module.Finite R
      (MvPolynomial.restrictSupport R {exponent : σ →₀ ℕ | ∀ i, exponent i < D i}) :=
  Module.Finite.of_basis (MvPolynomial.basisRestrictSupport R _)

/-- The bounded-support polynomial subspace has dimension the product of the coordinate bounds. -/
theorem finrank_bounded_support {K : Type*} [Field K] [Fintype σ] [DecidableEq σ] (D : σ → ℕ) :
    Module.finrank K
        (MvPolynomial.restrictSupport K {exponent : σ →₀ ℕ | ∀ i, exponent i < D i}) =
      ∏ i, D i := by
  have := finite_bounded_support (R := K) (σ := σ) D
  rw [Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport K _)]
  exact card_boundedExponent D

end PolynomialSystems
