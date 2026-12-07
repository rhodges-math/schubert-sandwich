import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Sign.Basic

/-! # Determinants with polynomial numerators and denominators -/

namespace PolynomialSystems

open Matrix
open scoped BigOperators

variable {R K ι : Type*} [CommRing R] [Field K] [Fintype ι] [DecidableEq ι]

/-- Clear denominators separately in each row by multiplying each numerator
by all the other denominators in that row. -/
def clearedRowMatrix (N D : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun i j => N i j * ∏ k ∈ Finset.univ.erase j, D i k

private theorem clearedRowMatrix_map (f : R →+* K) (N D : Matrix ι ι R)
    (hD : ∀ i j, f (D i j) ≠ 0) :
    (clearedRowMatrix N D).map f =
      diagonal (fun i => ∏ j, f (D i j)) *
        (Matrix.of fun i j => f (N i j) / f (D i j)) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.diagonal_mul, Matrix.of_apply]
  change f (N i j * ∏ k ∈ Finset.univ.erase j, D i k) =
    (∏ k, f (D i k)) * (f (N i j) / f (D i j))
  rw [map_mul, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  rw [mul_comm (f (D i j)), mul_assoc, mul_comm (f (D i j)),
    div_mul_cancel₀ _ (hD i j), mul_comm]

/-- A single polynomial sign test reads a rational sign at a specialization
where the denominator is nonzero. -/
theorem sign_div_eq_sign_mul [LinearOrder K] [IsStrictOrderedRing K] {a b : K} (hb : b ≠ 0) :
    SignType.sign (a / b) = SignType.sign (a * b) := by
  have h : a * b = (a / b) * b ^ 2 := by
    rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hb]
  rw [h, sign_mul, sign_pos (sq_pos_of_ne_zero hb), mul_one]

end PolynomialSystems
