import SchubertSandwich.AlgebraicAlgorithms.Algebra.Flat.UnivariateChart
import SchubertSandwich.PolynomialSystems.Elimination.ProjectionRankTests

/-! # Flattened characteristic pencils and their coefficients -/

namespace PolynomialSystems

open Matrix
open scoped Polynomial

/-- Flatten the coefficient variables and the characteristic variable into one polynomial ring.
The characteristic variable occupies the first coordinate. -/
noncomputable def flattenedCharPencil {b n : ℕ}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin b) ℤ)) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (b + 1)) ℤ) :=
  (flattenUnivariate b).mapMatrix A.charmatrix

/-- Extracting the characteristic degree from the flattened determinant gives the base
coefficients of the corresponding characteristic coefficient. -/
theorem flattenedCharPencil_det_coeff {b n : ℕ}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin b) ℤ))
    (k : ℕ) (e : Fin b →₀ ℕ) :
    (flattenedCharPencil A).det.coeff (e.cons k) = (A.charpoly.coeff k).coeff e := by
  rw [flattenedCharPencil, ← RingHom.map_det]
  exact flattenUnivariate_coeff A.charpoly k e

/-- The Sylvester Gram rank polynomial is read at one characteristic degree of the flattened
characteristic pencil of the Gram matrix. -/
theorem sylvesterGramCoeff_flattenedPencil {b : ℕ}
    (p q : Polynomial (MvPolynomial (Fin b) ℤ)) (m n k : ℕ) (e : Fin b →₀ ℕ) :
    let A := p.sylvester q m n
    (sylvesterGramCoeff p q m n k).coeff e =
      (flattenedCharPencil (A.transpose * A)).det.coeff (e.cons k) :=
  (flattenedCharPencil_det_coeff _ k e).symm

end PolynomialSystems
