import SchubertSandwich.FlagVarieties.Foundations.Flags.GrassmannianTransport
import SchubertSandwich.FlagVarieties.Foundations.Flags.MatrixChartBaseChange
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Polynomial parameters for the normalized matrix chart

Matrices are represented by evaluations of a polynomial ring with one
variable per entry. Their normalized Grassmannian points form a
natural transformation, injective at every algebra. This is the affine
parameter family of the chart; the regular overlap maps between such charts
are `Schemes/MatrixOverlapMap.lean`.
-/

namespace FlagVarieties.Foundations.QuotientCharts

open CategoryTheory TensorProduct

attribute [local ext high] ConcreteCategory.hom_ext

universe u

variable (R : Type u) [CommRing R] (d c : ℕ)

/-- Polynomial evaluations are exactly the matrix parameters. -/
noncomputable def matrixEvaluationEquiv (A : Type*) [CommRing A] [Algebra R A] :
    (MvPolynomial (Fin d × Fin c) R →ₐ[R] A) ≃ Matrix (Fin d) (Fin c) A where
  toFun φ i j := φ (MvPolynomial.X (i, j))
  invFun C := MvPolynomial.aeval (fun ij => C ij.1 ij.2)
  left_inv φ := by
    ext ij
    simp
  right_inv C := by
    ext i j
    simp

/-- Matrix evaluation reads a polynomial variable at its row and column. -/
@[simp] theorem matrixEvaluationEquiv_apply (A : Type*) [CommRing A] [Algebra R A]
    (φ : MvPolynomial (Fin d × Fin c) R →ₐ[R] A) (i : Fin d) (j : Fin c) :
    matrixEvaluationEquiv R d c A φ i j = φ (MvPolynomial.X (i, j)) := rfl

/-- Matrix evaluation commutes with postcomposition by an algebra map. -/
theorem matrixEvaluationEquiv_comp {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B)
    (φ : MvPolynomial (Fin d × Fin c) R →ₐ[R] A) :
    matrixEvaluationEquiv R d c B (f.comp φ) = (matrixEvaluationEquiv R d c A φ).map f := rfl


end FlagVarieties.Foundations.QuotientCharts
