import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.Factor
import Mathlib.Algebra.BigOperators.Fin

/-! # Interleaving the two rational coordinates of the Newton system -/

namespace PolynomialSystems

open Matrix Finset
open scoped Matrix BigOperators

private def gaussianCoordinateAddHom (c : Fin 2) : GaussianRational →+ ℚ where
  toFun z := if c.val = 0 then z.re else z.im
  map_zero' := by simp
  map_add' _ _ := by split <;> simp_all

/-- A Gaussian vector occupies adjacent real and imaginary slots. -/
def gaussianInterleavedVector {n : ℕ} (v : Fin n → GaussianRational) : Fin (n * 2) → ℚ :=
  fun i =>
    let c := finProdFinEquiv.symm i
    gaussianCoordinateAddHom c.2 (v c.1)

/-- Gaussian multiplication becomes a two-by-two real block. -/
def gaussianMultiplicationEntry (z : GaussianRational) (r c : Fin 2) : ℚ :=
  if r = c then z.re else if r.val = 0 then -z.im else z.im

/-- Convert each Gaussian matrix entry to its rational multiplication block. -/
def gaussianInterleavedMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) GaussianRational) :
    Matrix (Fin (n * 2)) (Fin (n * 2)) ℚ :=
  fun i j =>
    let r := finProdFinEquiv.symm i
    let c := finProdFinEquiv.symm j
    gaussianMultiplicationEntry (M r.1 c.1) r.2 c.2

/-- The interleaved vector index selects the real or imaginary component of the original entry. -/
@[simp] theorem gaussianInterleavedVector_at {n : ℕ} (v : Fin n → GaussianRational)
    (i : Fin n) (c : Fin 2) :
    gaussianInterleavedVector v (finProdFinEquiv (i, c)) =
      if c.val = 0 then (v i).re else (v i).im := by
  simp [gaussianInterleavedVector, gaussianCoordinateAddHom]

/-- A pair of interleaved indices reads the indicated entry of the corresponding multiplication
block. -/
@[simp] theorem gaussianInterleavedMatrix_at {n : ℕ} (M : Matrix (Fin n) (Fin n) GaussianRational)
    (i j : Fin n) (r c : Fin 2) :
    gaussianInterleavedMatrix M (finProdFinEquiv (i, r)) (finProdFinEquiv (j, c)) =
      gaussianMultiplicationEntry (M i j) r c := by
  simp [gaussianInterleavedMatrix]

private theorem gaussianMultiplicationEntry_sum (z w : GaussianRational) (r : Fin 2) :
    (∑ c : Fin 2, gaussianMultiplicationEntry z r c * gaussianCoordinateAddHom c w) =
      gaussianCoordinateAddHom r (z * w) := by
  fin_cases r <;>
    simp [Fin.sum_univ_two, gaussianMultiplicationEntry, gaussianCoordinateAddHom, neg_mul,
      add_comm]

/-- The interleaved matrix acts on the interleaved vector by exact Gaussian multiplication. -/
theorem gaussianInterleaved_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) GaussianRational)
    (v : Fin n → GaussianRational) :
    gaussianInterleavedMatrix M *ᵥ gaussianInterleavedVector v =
      gaussianInterleavedVector (M *ᵥ v) := by
  funext i
  obtain ⟨⟨row, r⟩, rfl⟩ := finProdFinEquiv.surjective i
  change (∑ j, gaussianInterleavedMatrix M (finProdFinEquiv (row, r)) j *
    gaussianInterleavedVector v j) = gaussianInterleavedVector (M *ᵥ v) (finProdFinEquiv (row, r))
  rw [← Equiv.sum_comp finProdFinEquiv]
  rw [Fintype.sum_prod_type]
  simp only [gaussianInterleavedMatrix_at, gaussianInterleavedVector_at]
  change (∑ j : Fin n, ∑ c : Fin 2,
    gaussianMultiplicationEntry (M row j) r c * gaussianCoordinateAddHom c (v j)) =
    gaussianCoordinateAddHom r (∑ j : Fin n, M row j * v j)
  simp only [gaussianMultiplicationEntry_sum, map_sum]

end PolynomialSystems
