import SchubertSandwich.FlagVarieties.TypeA.Polynomials.DividedMonomials

/-! # Alternating quotients and the twisted product rule

The finite monomial sums telescope after multiplication by the adjacent
root. Cancelling that nonzero root proves the twisted product rule,
variable-swap invariance, and the square-zero relation.
-/

namespace Schubert

noncomputable section

open FinPermutation

variable {n : ℕ}

private theorem positive_monomial_telescoping
    (a : Fin n →₀ ℕ) (i : AdjacentPosition n)
    (h : a i.right < a i.left) :
    (MvPolynomial.X i.left - MvPolynomial.X i.right) *
        (∑ k ∈ Finset.range (a i.left - a i.right),
          MvPolynomial.monomial
            (replaceAdjacentExponents a i
              (a i.left - 1 - k) (a i.right + k)) (1 : ℤ)) =
      MvPolynomial.monomial a 1 -
        MvPolynomial.monomial
          (replaceAdjacentExponents a i (a i.right) (a i.left)) 1 := by
  let F : ℕ → BorelPresentation.PolynomialRing n := fun k =>
    MvPolynomial.monomial
      (replaceAdjacentExponents a i
        (a i.left - k) (a i.right + k)) 1
  rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (a i.left - a i.right),
      MvPolynomial.X i.left *
          MvPolynomial.monomial
            (replaceAdjacentExponents a i
              (a i.left - 1 - k) (a i.right + k)) (1 : ℤ) -
        MvPolynomial.X i.right *
          MvPolynomial.monomial
            (replaceAdjacentExponents a i
              (a i.left - 1 - k) (a i.right + k)) 1 =
        F k - F (k + 1) := by
    intro k hk
    simp only [Finset.mem_range] at hk
    have hkleft : k < a i.left :=
      lt_of_lt_of_le hk (Nat.sub_le _ _)
    rw [X_left_mul_replaceAdjacentExponents,
      X_right_mul_replaceAdjacentExponents]
    dsimp [F]
    congr 4 <;> omega
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_range_sub']
  dsimp [F]
  have hendLeft : a i.left - (a i.left - a i.right) = a i.right := by
    omega
  have hendRight : a i.right + (a i.left - a i.right) = a i.left := by
    omega
  rw [hendLeft, hendRight, replaceAdjacentExponents_self]

private theorem negative_monomial_telescoping
    (a : Fin n →₀ ℕ) (i : AdjacentPosition n)
    (h : a i.left < a i.right) :
    (MvPolynomial.X i.left - MvPolynomial.X i.right) *
        (-∑ k ∈ Finset.range (a i.right - a i.left),
          MvPolynomial.monomial
            (replaceAdjacentExponents a i
              (a i.left + k) (a i.right - 1 - k)) (1 : ℤ)) =
      MvPolynomial.monomial a 1 -
        MvPolynomial.monomial
          (replaceAdjacentExponents a i (a i.right) (a i.left)) 1 := by
  let F : ℕ → BorelPresentation.PolynomialRing n := fun k =>
    MvPolynomial.monomial
      (replaceAdjacentExponents a i
        (a i.left + k) (a i.right - k)) 1
  rw [mul_neg, sub_mul, neg_sub, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (a i.right - a i.left),
      MvPolynomial.X i.right *
          MvPolynomial.monomial
            (replaceAdjacentExponents a i
              (a i.left + k) (a i.right - 1 - k)) (1 : ℤ) -
        MvPolynomial.X i.left *
          MvPolynomial.monomial
            (replaceAdjacentExponents a i
              (a i.left + k) (a i.right - 1 - k)) 1 =
        F k - F (k + 1) := by
    intro k hk
    simp only [Finset.mem_range] at hk
    have hkright : k < a i.right :=
      lt_of_lt_of_le hk (Nat.sub_le _ _)
    rw [X_right_mul_replaceAdjacentExponents,
      X_left_mul_replaceAdjacentExponents]
    dsimp [F]
    congr 4 <;> omega
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_range_sub']
  dsimp [F]
  have hendLeft : a i.left + (a i.right - a i.left) = a i.right := by
    omega
  have hendRight : a i.right - (a i.right - a i.left) = a i.left := by
    omega
  rw [hendLeft, hendRight, replaceAdjacentExponents_self]

/-- The finite monomial formula is the polynomial quotient of the alternating
difference by the adjacent root.  This coefficient-one statement is the
telescoping core of the integral divided-difference theory. -/
theorem monomialDividedDifference.root_mul
    (i : AdjacentPosition n) (a : Fin n →₀ ℕ) :
    (MvPolynomial.X i.left - MvPolynomial.X i.right) *
        monomialDividedDifference i a =
      MvPolynomial.monomial a 1 -
        adjacentVariableSwap i (MvPolynomial.monomial a 1) := by
  rw [adjacentVariableSwap_monomial]
  by_cases hrightLeft : a i.right < a i.left
  · simpa [monomialDividedDifference, hrightLeft] using
      positive_monomial_telescoping a i hrightLeft
  · by_cases hleftRight : a i.left < a i.right
    · simpa [monomialDividedDifference, hrightLeft, hleftRight] using
        negative_monomial_telescoping a i hleftRight
    · have heq : a i.left = a i.right := by omega
      rw [monomialDividedDifference_equal i a heq]
      rw [mul_zero]
      have hreplace :
          replaceAdjacentExponents a i (a i.right) (a i.left) = a := by
        simpa only [heq] using replaceAdjacentExponents_self a i
      rw [hreplace, sub_self]

/-- The adjacent root times a monomial's divided difference is its alternating swap difference. -/
theorem adjacentDividedDifference.monomial_root
    (i : AdjacentPosition n) (a : Fin n →₀ ℕ) (c : ℤ) :
    (MvPolynomial.X i.left - MvPolynomial.X i.right) *
        adjacentDividedDifference i (MvPolynomial.monomial a c) =
      MvPolynomial.monomial a c -
        adjacentVariableSwap i (MvPolynomial.monomial a c) := by
  rw [adjacentDividedDifference_monomial]
  rw [show MvPolynomial.monomial a c =
      c • MvPolynomial.monomial a (1 : ℤ) by
        rw [MvPolynomial.smul_monomial]
        simp]
  rw [map_smul, mul_smul_comm,
    monomialDividedDifference.root_mul, smul_sub]

/-- Fundamental identity for the integral type-A divided difference:
`(x_i-x_(i+1)) ∂ᵢ(p) = p-sᵢ(p)`. -/
theorem adjacentDividedDifference.root_mul
    (i : AdjacentPosition n)
    (p : BorelPresentation.PolynomialRing n) :
    (MvPolynomial.X i.left - MvPolynomial.X i.right) *
        adjacentDividedDifference i p =
      p - adjacentVariableSwap i p := by
  induction p using MvPolynomial.monomial_add_induction_on with
  | C c =>
      simpa [MvPolynomial.C_apply] using
        adjacentDividedDifference.monomial_root i 0 c
  | monomial_add a c f _ _ ih =>
      rw [map_add, map_add, mul_add, ih,
        adjacentDividedDifference.monomial_root]
      abel

/-- The difference of the left and right adjacent variables is nonzero. -/
theorem adjacentRoot_ne_zero (i : AdjacentPosition n) :
    (MvPolynomial.X i.left - MvPolynomial.X i.right :
      BorelPresentation.PolynomialRing n) ≠ 0 := by
  rw [sub_ne_zero]
  exact fun h => i.left_ne_right (MvPolynomial.X_injective h)

/-- A divided difference is invariant under the adjacent variable swap. -/
theorem adjacentDividedDifference.swap_left
    (i : AdjacentPosition n)
    (p : BorelPresentation.PolynomialRing n) :
    adjacentVariableSwap i (adjacentDividedDifference i p) =
      adjacentDividedDifference i p := by
  apply mul_left_cancel₀ (adjacentRoot_ne_zero i)
  have hmap := congrArg (fun q : BorelPresentation.PolynomialRing n =>
      adjacentVariableSwap i q)
    (adjacentDividedDifference.root_mul i p)
  simp only [map_mul, map_sub, adjacentVariableSwap_X_left,
    adjacentVariableSwap_X_right, adjacentVariableSwap_involutive] at hmap
  calc
    (MvPolynomial.X i.left - MvPolynomial.X i.right) *
        adjacentVariableSwap i (adjacentDividedDifference i p) =
      -((MvPolynomial.X i.right - MvPolynomial.X i.left) *
        adjacentVariableSwap i (adjacentDividedDifference i p)) := by ring
    _ = -(adjacentVariableSwap i p - p) := by rw [hmap]
    _ = p - adjacentVariableSwap i p := by ring
    _ = (MvPolynomial.X i.left - MvPolynomial.X i.right) *
        adjacentDividedDifference i p := by
          rw [adjacentDividedDifference.root_mul]

/-- Nil-Coxeter square relation `∂ᵢ²=0`. -/
@[simp] private theorem adjacentDividedDifference_sq
    (i : AdjacentPosition n)
    (p : BorelPresentation.PolynomialRing n) :
    adjacentDividedDifference i (adjacentDividedDifference i p) = 0 := by
  apply mul_left_cancel₀ (adjacentRoot_ne_zero i)
  rw [adjacentDividedDifference.root_mul,
    adjacentDividedDifference.swap_left, sub_self, mul_zero]

end

end Schubert
