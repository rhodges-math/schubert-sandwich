import SchubertSandwich.PolynomialSystems.Remainder
import SchubertSandwich.PolynomialSystems.Truncation
import SchubertSandwich.PolynomialSystems.MatrixPencil
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! # Dimension bounds for diagonally perturbed quotients

An invertible excess coefficient matrix reduces a total-degree truncation to bounded
monomial support. Stabilization then makes those bounded monomials span the full quotient.
-/

namespace PolynomialSystems

variable {K σ : Type*} [Field K] [Fintype σ] [DecidableEq σ]

/-- Invertible excess relations reduce every truncated class to bounded monomial support. -/
theorem truncated_image_le_bounded {f : σ → MvPolynomial σ K} {D : σ → ℕ} {m : ℕ}
    (hdegree : ∀ i, (f i).totalDegree ≤ D i) (ε : K)
    (hdet : (Matrix.scalar (ExcessExponent σ D m) ε + relationMatrix f D m).det ≠ 0) :
    (MvPolynomial.restrictTotalDegree σ K m).map
        (Ideal.Quotient.mkₐ K (perturbationIdeal f D ε)).toLinearMap ≤
      (MvPolynomial.restrictSupport K {exponent : σ →₀ ℕ | ∀ i, exponent i < D i}).map
        (Ideal.Quotient.mkₐ K (perturbationIdeal f D ε)).toLinearMap := by
  rintro x ⟨p, hp, rfl⟩
  exact ⟨excessRemainder f D m ε p,
    bounded_support_of_coeff_zero (excessRemainder_mem_truncation hdegree ε hp)
      (excessRemainder_coeff f D m ε p hdet), excessRemainder_quotient f D m ε p⟩

/-- A single nonsingular truncation makes the bounded monomials span the whole quotient. -/
theorem bounded_image_eq_top {f : σ → MvPolynomial σ K} {D : σ → ℕ}
    (hdegree : ∀ i, (f i).totalDegree ≤ D i) (ε : K)
    (hdet : (Matrix.scalar (ExcessExponent σ D (exponentBoxDegree D + 1)) ε +
      relationMatrix f D (exponentBoxDegree D + 1)).det ≠ 0) :
    (MvPolynomial.restrictSupport K {exponent : σ →₀ ℕ | ∀ i, exponent i < D i}).map
      (Ideal.Quotient.mkₐ K (perturbationIdeal f D ε)).toLinearMap = ⊤ := by
  have hreduce := truncated_image_le_bounded hdegree ε hdet
  have hstable := hreduce.trans
    (Submodule.map_mono (bounded_support_le_degree (R := K) (σ := σ) D))
  have htop := quotient_truncation_eq_top (perturbationIdeal f D ε)
    (exponentBoxDegree D) hstable
  apply top_unique
  rw [← htop]
  apply le_trans _ hreduce
  apply Submodule.map_mono
  exact MvPolynomial.restrictSupport_mono K fun _ h => h.trans (Nat.le_succ _)

/-- Bounded monomial classes give a surjection from their finite-dimensional subspace. -/
theorem bounded_projection_surjective {f : σ → MvPolynomial σ K} {D : σ → ℕ}
    (hdegree : ∀ i, (f i).totalDegree ≤ D i) (ε : K)
    (hdet : (Matrix.scalar (ExcessExponent σ D (exponentBoxDegree D + 1)) ε +
      relationMatrix f D (exponentBoxDegree D + 1)).det ≠ 0) :
    Function.Surjective
      ((Ideal.Quotient.mkₐ K (perturbationIdeal f D ε)).toLinearMap.domRestrict
        (MvPolynomial.restrictSupport K {exponent : σ →₀ ℕ | ∀ i, exponent i < D i})) := by
  intro x
  have hx : x ∈ (MvPolynomial.restrictSupport K
      {exponent : σ →₀ ℕ | ∀ i, exponent i < D i}).map
      (Ideal.Quotient.mkₐ K (perturbationIdeal f D ε)).toLinearMap := by
    rw [bounded_image_eq_top hdegree ε hdet]
    trivial
  obtain ⟨p, hp, hpx⟩ := hx
  exact ⟨⟨p, hp⟩, hpx⟩

/-- The generic diagonally perturbed quotient is finite-dimensional. -/
theorem finite_perturbation_quotient {f : σ → MvPolynomial σ K} {D : σ → ℕ}
    (hdegree : ∀ i, (f i).totalDegree ≤ D i) (ε : K)
    (hdet : (Matrix.scalar (ExcessExponent σ D (exponentBoxDegree D + 1)) ε +
      relationMatrix f D (exponentBoxDegree D + 1)).det ≠ 0) :
    Module.Finite K (MvPolynomial σ K ⧸ perturbationIdeal f D ε) := by
  have := finite_bounded_support (R := K) (σ := σ) D
  exact Module.Finite.of_surjective _ (bounded_projection_surjective hdegree ε hdet)

/-- A nonsingular perturbation quotient has dimension at most the product of the equation
degree bounds. -/
theorem finrank_perturbation_quotient_le {f : σ → MvPolynomial σ K} {D : σ → ℕ}
    (hdegree : ∀ i, (f i).totalDegree ≤ D i) (ε : K)
    (hdet : (Matrix.scalar (ExcessExponent σ D (exponentBoxDegree D + 1)) ε +
      relationMatrix f D (exponentBoxDegree D + 1)).det ≠ 0) :
    Module.finrank K (MvPolynomial σ K ⧸ perturbationIdeal f D ε) ≤ ∏ i, D i := by
  have := finite_bounded_support (R := K) (σ := σ) D
  rw [← finrank_bounded_support (K := K) (σ := σ) D]
  exact LinearMap.finrank_le_finrank_of_surjective
    (bounded_projection_surjective hdegree ε hdet)

end PolynomialSystems
