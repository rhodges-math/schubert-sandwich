import SchubertSandwich.FlagVarieties.TypeA.Polynomials.DividedDifferences
import Mathlib.GroupTheory.Perm.Sign

/-! # Adjacent simple roots and their long root

Consecutive adjacent positions determine three positive roots. Variable
swaps permute or negate these roots, and their Vandermonde product is
nonzero in the integral polynomial ring.
-/

namespace Schubert

noncomputable section

open FinPermutation

variable {n : ℕ}

/-- The simple root `x_i-x_(i+1)`. -/
def adjacentRootPolynomial (a : AdjacentPosition n) :
    BorelPresentation.PolynomialRing n :=
  MvPolynomial.X a.left - MvPolynomial.X a.right

/-- For consecutive adjacent positions, the intervening long root
`x_i-x_(i+2)`. -/
def consecutiveLongRoot (a b : AdjacentPosition n) :
    BorelPresentation.PolynomialRing n :=
  MvPolynomial.X a.left - MvPolynomial.X b.right

/-- An adjacent root polynomial is nonzero because its variable indices are distinct. -/
theorem adjacentRootPolynomial_ne_zero (a : AdjacentPosition n) :
    adjacentRootPolynomial a ≠ 0 :=
  adjacentRoot_ne_zero a

private theorem consecutive_endpoint_ne
    (a b : AdjacentPosition n) (hab : a.right = b.left) :
    a.left ≠ b.right :=
  (a.left_lt_right.trans (hab ▸ b.left_lt_right)).ne

private theorem b_right_ne_a_right
    (a b : AdjacentPosition n) (hab : a.right = b.left) :
    b.right ≠ a.right := by
  rw [hab]
  exact b.left_ne_right.symm

private theorem a_left_ne_b_left
    (a b : AdjacentPosition n) (hab : a.right = b.left) :
    a.left ≠ b.left := by
  rw [← hab]
  exact a.left_ne_right

/-- The first consecutive swap sends the second simple root to the intervening long root. -/
theorem swap_a_root_b
    (a b : AdjacentPosition n) (hab : a.right = b.left) :
    adjacentVariableSwap a (adjacentRootPolynomial b) =
      consecutiveLongRoot a b := by
  rw [adjacentRootPolynomial, consecutiveLongRoot, map_sub, ← hab,
    adjacentVariableSwap_X_right]
  rw [adjacentVariableSwap_X_other a b.right
    (consecutive_endpoint_ne a b hab).symm
    (b_right_ne_a_right a b hab)]

/-- The first consecutive swap sends the long root to the second simple root. -/
theorem swap_a_longRoot
    (a b : AdjacentPosition n) (hab : a.right = b.left) :
    adjacentVariableSwap a (consecutiveLongRoot a b) =
      adjacentRootPolynomial b := by
  rw [consecutiveLongRoot, adjacentRootPolynomial, map_sub,
    adjacentVariableSwap_X_left]
  rw [adjacentVariableSwap_X_other a b.right
    (consecutive_endpoint_ne a b hab).symm
    (b_right_ne_a_right a b hab), hab]

/-- The second consecutive swap sends the first simple root to the intervening long root. -/
theorem swap_b_root_a
    (a b : AdjacentPosition n) (hab : a.right = b.left) :
    adjacentVariableSwap b (adjacentRootPolynomial a) =
      consecutiveLongRoot a b := by
  rw [adjacentRootPolynomial, consecutiveLongRoot, map_sub, hab,
    adjacentVariableSwap_X_left]
  rw [adjacentVariableSwap_X_other b a.left
    (a_left_ne_b_left a b hab) (consecutive_endpoint_ne a b hab)]

/-- The second consecutive swap sends the long root to the first simple root. -/
theorem swap_b_longRoot
    (a b : AdjacentPosition n) (hab : a.right = b.left) :
    adjacentVariableSwap b (consecutiveLongRoot a b) =
      adjacentRootPolynomial a := by
  rw [consecutiveLongRoot, adjacentRootPolynomial, map_sub,
    adjacentVariableSwap_X_right, ← hab]
  rw [adjacentVariableSwap_X_other b a.left
    (a_left_ne_b_left a b hab) (consecutive_endpoint_ne a b hab)]

/-- The sum of consecutive simple roots is their intervening long root. -/
theorem adjacentRoot_add_eq_longRoot
    (a b : AdjacentPosition n) (hab : a.right = b.left) :
    adjacentRootPolynomial a + adjacentRootPolynomial b =
      consecutiveLongRoot a b := by
  simp [adjacentRootPolynomial, consecutiveLongRoot, hab]

private theorem consecutiveLongRoot_ne_zero
    (a b : AdjacentPosition n) (hab : a.right = b.left) :
    consecutiveLongRoot a b ≠ 0 := by
  rw [consecutiveLongRoot, sub_ne_zero]
  exact fun h => (consecutive_endpoint_ne a b hab)
    (MvPolynomial.X_injective h)

/-- The three positive roots occurring in an adjacent braid have nonzero
product.  This is the factor cancelled in the integral proof below. -/
theorem adjacentVandermonde_ne_zero
    (a b : AdjacentPosition n) (hab : a.right = b.left) :
    adjacentRootPolynomial a * consecutiveLongRoot a b *
        adjacentRootPolynomial b ≠ 0 :=
  mul_ne_zero
    (mul_ne_zero (adjacentRootPolynomial_ne_zero a)
      (consecutiveLongRoot_ne_zero a b hab))
    (adjacentRootPolynomial_ne_zero b)

end

end Schubert
