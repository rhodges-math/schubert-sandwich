import SchubertSandwich.FlagVarieties.Schubert.SimpleBruhat
import SchubertSandwich.FlagVarieties.Schubert.MonomialMatrices

/-! # Signs of adjacent permutation representatives

The determinant-one representative of an adjacent swap has one negative
column. Multiplication updates the permutation and its unit column weights.
-/

noncomputable section

namespace SchubertIntersections

open Schubert.FinPermutation
open scoped Classical

variable {K : Type*} [Field K] {n : ℕ}

/-- The right active column is negated by the signed adjacent swap. -/
def signedSwapWeights (a : AdjacentPosition n) : Fin n → Kˣ :=
  fun j => if j = a.right then -1 else 1

/-- The zero-parameter adjacent representative has the stated permutation and signs. -/
theorem monomialMatrix_signedSwap (a : AdjacentPosition n) :
    monomialMatrix (adjacentTransposition a) (signedSwapWeights a : Fin n → Kˣ) =
      simpleBruhatMatrix a (0 : K) := by
  ext i j
  by_cases hj : j = a.left
  · subst j
    have h := mul_simpleBruhat_left a (0 : K) (1 : Matrix (Fin n) (Fin n) K) i
    simp only [Matrix.one_mul, zero_mul, zero_add] at h
    rw [h]
    simp [monomialMatrix, adjacentTransposition, signedSwapWeights,
      a.left_ne_right, Matrix.one_apply, eq_comm]
  · by_cases hk : j = a.right
    · subst j
      have h := mul_simpleBruhat_right a (0 : K) (1 : Matrix (Fin n) (Fin n) K) i
      simp only [Matrix.one_mul] at h
      rw [h]
      by_cases hi : i = a.left <;>
        simp [monomialMatrix, adjacentTransposition, signedSwapWeights,
          Matrix.one_apply, hi, eq_comm]
    · have h := mul_simpleBruhat_other a (0 : K) (1 : Matrix (Fin n) (Fin n) K) j i hj hk
      simp only [Matrix.one_mul] at h
      rw [h]
      have hswap : adjacentTransposition a j = j :=
        Equiv.swap_apply_of_ne_of_ne hj hk
      simp [monomialMatrix, signedSwapWeights, hswap, hk,
        Matrix.one_apply, eq_comm]

/-- Updated column weights after appending one signed adjacent swap. -/
def signedNextWeights (a : AdjacentPosition n) (d : Fin n → Kˣ) : Fin n → Kˣ :=
  fun j => d (adjacentTransposition a j) * signedSwapWeights a j

/-- A signed adjacent swap updates the permutation and its concrete column weights. -/
theorem monomialMatrix_mul_signedSwap (w : Equiv.Perm (Fin n)) (d : Fin n → Kˣ)
    (a : AdjacentPosition n) :
    monomialMatrix w d * simpleBruhatMatrix a (0 : K) =
      monomialMatrix (rightAdjacentSwap w a) (signedNextWeights a d) := by
  rw [← monomialMatrix_signedSwap, monomialMatrix_mul_monomial]
  rfl

end SchubertIntersections
