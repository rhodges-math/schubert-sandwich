import SchubertSandwich.PolynomialSystems.Exponents
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Indices for truncated polynomial relations

Total-degree truncations have finite monomial index sets. The indices with a coordinate
at least the degree bound select the corresponding equation in a diagonal perturbation.
-/

namespace PolynomialSystems

/-- Exponent vectors within a total-degree truncation. -/
abbrev TruncatedExponent (σ : Type*) (m : ℕ) : Type _ :=
  ↥{exponent : σ →₀ ℕ | exponent.sum (fun _ value => value) ≤ m}

/-- Monomial indices of a finite-variable truncation form a finite type. -/
noncomputable instance {σ : Type*} [Finite σ] (m : ℕ) :
    Fintype (TruncatedExponent σ m) := by
  letI : Module.Finite ℚ
      (MvPolynomial.restrictSupport ℚ {exponent : σ →₀ ℕ |
        exponent.sum (fun _ value => value) ≤ m}) :=
    inferInstanceAs (Module.Finite ℚ (MvPolynomial.restrictTotalDegree σ ℚ m))
  have : Finite (TruncatedExponent σ m) :=
    (MvPolynomial.basisRestrictSupport ℚ {exponent : σ →₀ ℕ |
      exponent.sum (fun _ value => value) ≤ m}).linearIndependent.finite
  exact Fintype.ofFinite _

/-- Truncated exponents having a coordinate at least the degree bound. -/
abbrev ExcessExponent (σ : Type*) (D : σ → ℕ) (m : ℕ) :=
  {exponent : TruncatedExponent σ m // ∃ i, D i ≤ exponent.1 i}

/-- Excess exponents form a finite type. -/
noncomputable instance {σ : Type*} [Finite σ] (D : σ → ℕ) (m : ℕ) :
    Fintype (ExcessExponent σ D m) :=
  Fintype.ofFinite _

/-- Select a coordinate of an excess exponent whose value is at least the degree bound. -/
noncomputable def largeCoordinate {σ : Type*} {D : σ → ℕ} {m : ℕ}
    (exponent : ExcessExponent σ D m) : σ :=
  Classical.choose exponent.2

/-- The selected coordinate has exponent at least the degree bound. -/
theorem largeCoordinate_spec {σ : Type*} {D : σ → ℕ} {m : ℕ} (exponent : ExcessExponent σ D m) :
    D (largeCoordinate exponent) ≤ exponent.1.1 (largeCoordinate exponent) :=
  Classical.choose_spec exponent.2

end PolynomialSystems
