import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Polynomial
import SchubertSandwich.PolynomialSystems.Elimination.DegreeMeasure

/-! # Recover a determinant coefficient from integer determinant samples -/

namespace PolynomialSystems

open MvPolynomial Matrix

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluate a polynomial matrix at the powers associated with one radix point. -/
def radixMatrixSample (base : ℕ) (A : Matrix ι ι (MvPolynomial (Fin n) ℤ)) (z : ℤ) :
    Matrix ι ι ℤ :=
  A.map (MvPolynomial.eval (fun i : Fin n => z ^ (base ^ i.val)))

/-- Taking the determinant of the sampled matrix gives the same value as sampling its radix-encoded
determinant. -/
theorem radixMatrixSample_det (base : ℕ) (A : Matrix ι ι (MvPolynomial (Fin n) ℤ)) (z : ℤ) :
    (radixMatrixSample base A z).det = (radixPolynomial base A.det).eval z := by
  rw [eval_radixPolynomial]
  exact ((MvPolynomial.eval (fun i : Fin n => z ^ (base ^ i.val))).map_det A).symm

end PolynomialSystems
