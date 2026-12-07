import SchubertSandwich.PolynomialSystems.Relations
import Mathlib.Data.Matrix.Basic

/-! # Coefficient matrices of monomial relations

Rows and columns are indexed by excess exponents. The coefficient matrix of the
perturbed relations is the original coefficient matrix plus a scalar diagonal matrix.
-/

namespace PolynomialSystems

variable {R σ : Type*} [CommSemiring R]

/-- Excess coefficients of the original monomial equation multiples. -/
noncomputable def relationMatrix (f : σ → MvPolynomial σ R) (D : σ → ℕ) (m : ℕ) :
    Matrix (ExcessExponent σ D m) (ExcessExponent σ D m) R :=
  fun row column => (perturbationRelation f D 0 column).coeff row.1.1

/-- Adding matching pure powers shifts the excess coefficient matrix by the scalar identity. -/
theorem relation_coefficients_eq [Finite σ] [DecidableEq σ] (f : σ → MvPolynomial σ R)
    (D : σ → ℕ) (m : ℕ) (ε : R) :
    Matrix.of (fun row column : ExcessExponent σ D m =>
        (perturbationRelation f D ε column).coeff row.1.1) =
      Matrix.scalar (ExcessExponent σ D m) ε + relationMatrix f D m := by
  ext row column
  by_cases h : row = column
  · subst column
    simp [relationMatrix, perturbationRelation_eq, Matrix.scalar_apply, add_comm]
  · have hvalue : column.1.1 ≠ row.1.1 := by
      intro hvalue
      exact h (Subtype.ext (Subtype.ext hvalue.symm))
    simp [relationMatrix, perturbationRelation_eq, Matrix.scalar_apply, h, hvalue]

end PolynomialSystems
