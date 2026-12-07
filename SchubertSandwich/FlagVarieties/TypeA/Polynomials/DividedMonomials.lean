import SchubertSandwich.FlagVarieties.TypeA.Polynomials.PolynomialRing
import SchubertSandwich.FlagVarieties.TypeA.Permutations.AdjacentTranspositions

/-! # Integral monomial divided differences

The adjacent divided difference is defined by finite geometric sums on
monomials and extended linearly. Exponent replacement records its terms
and gives the variable and coefficient evaluation formulas.
-/

namespace Schubert

noncomputable section

open FinPermutation

variable {n : ℕ}

/-- The algebra automorphism exchanging the two variables of an adjacent
position. -/
def adjacentVariableSwap (i : AdjacentPosition n) :
    BorelPresentation.PolynomialRing n ≃ₐ[ℤ]
      BorelPresentation.PolynomialRing n :=
  MvPolynomial.renameEquiv ℤ (adjacentTransposition i)

/-- The adjacent variable swap sends the left variable to the right variable. -/
@[simp] theorem adjacentVariableSwap_X_left
    (i : AdjacentPosition n) :
    adjacentVariableSwap i (MvPolynomial.X i.left) =
      MvPolynomial.X i.right := by
  simp [adjacentVariableSwap, adjacentTransposition]

/-- The adjacent variable swap sends the right variable to the left variable. -/
@[simp] theorem adjacentVariableSwap_X_right
    (i : AdjacentPosition n) :
    adjacentVariableSwap i (MvPolynomial.X i.right) =
      MvPolynomial.X i.left := by
  simp [adjacentVariableSwap, adjacentTransposition]

/-- The adjacent variable swap fixes variables outside its two-position support. -/
@[simp] theorem adjacentVariableSwap_X_other
    (i : AdjacentPosition n) (j : Fin n)
    (hjleft : j ≠ i.left) (hjright : j ≠ i.right) :
    adjacentVariableSwap i (MvPolynomial.X j) = MvPolynomial.X j := by
  simp [adjacentVariableSwap, adjacentTransposition,
    Equiv.swap_apply_of_ne_of_ne hjleft hjright]

/-- Exchanging the same adjacent variables twice is the identity. -/
@[simp] theorem adjacentVariableSwap_involutive
    (i : AdjacentPosition n)
    (p : BorelPresentation.PolynomialRing n) :
    adjacentVariableSwap i (adjacentVariableSwap i p) = p := by
  change MvPolynomial.rename (adjacentTransposition i)
    (MvPolynomial.rename (adjacentTransposition i) p) = p
  rw [MvPolynomial.rename_rename]
  have hcomp : adjacentTransposition i ∘ adjacentTransposition i = id := by
    funext j
    simp [adjacentTransposition]
  rw [hcomp, MvPolynomial.rename_id_apply]

/-- Replace the exponents at the two positions of an adjacent pair. -/
def replaceAdjacentExponents (a : Fin n →₀ ℕ)
    (i : AdjacentPosition n) (leftExponent rightExponent : ℕ) :
    Fin n →₀ ℕ :=
  (a.update i.left leftExponent).update i.right rightExponent

/-- The exponent replacement has the prescribed exponent at the left adjacent position. -/
@[simp] theorem replaceAdjacentExponents_left
    (a : Fin n →₀ ℕ) (i : AdjacentPosition n) (p q : ℕ) :
    replaceAdjacentExponents a i p q i.left = p := by
  simp [replaceAdjacentExponents, i.left_ne_right]

/-- The exponent replacement has the prescribed exponent at the right adjacent position. -/
@[simp] theorem replaceAdjacentExponents_right
    (a : Fin n →₀ ℕ) (i : AdjacentPosition n) (p q : ℕ) :
    replaceAdjacentExponents a i p q i.right = q := by
  simp [replaceAdjacentExponents]

/-- Replacing the adjacent exponents leaves every other exponent unchanged. -/
theorem replaceAdjacentExponents_of_ne
    (a : Fin n →₀ ℕ) (i : AdjacentPosition n) (p q : ℕ) (j : Fin n)
    (hjleft : j ≠ i.left) (hjright : j ≠ i.right) :
    replaceAdjacentExponents a i p q j = a j := by
  simp [replaceAdjacentExponents, hjleft, hjright]

/-- Adding the left unit exponent increments only the left replacement exponent. -/
theorem single_left_add_replaceAdjacentExponents
    (a : Fin n →₀ ℕ) (i : AdjacentPosition n) (p q : ℕ) :
    Finsupp.single i.left 1 + replaceAdjacentExponents a i p q =
      replaceAdjacentExponents a i (p + 1) q := by
  ext j
  by_cases hjleft : j = i.left
  · subst j
    simp [Nat.add_comm]
  · by_cases hjright : j = i.right
    · subst j
      simp [i.left_ne_right]
    · simp [replaceAdjacentExponents_of_ne _ _ _ _ _ hjleft hjright,
        Finsupp.single_eq_of_ne hjleft]

/-- Adding the right unit exponent increments only the right replacement exponent. -/
theorem replaceAdjacentExponents.add_right
    (a : Fin n →₀ ℕ) (i : AdjacentPosition n) (p q : ℕ) :
    Finsupp.single i.right 1 + replaceAdjacentExponents a i p q =
      replaceAdjacentExponents a i p (q + 1) := by
  ext j
  by_cases hjleft : j = i.left
  · subst j
    simp [i.left_ne_right]
  · by_cases hjright : j = i.right
    · subst j
      simp [Nat.add_comm]
    · simp [replaceAdjacentExponents_of_ne _ _ _ _ _ hjleft hjright,
        Finsupp.single_eq_of_ne hjright]

/-- Multiplying by the left variable increments the replacement monomial's left exponent. -/
theorem X_left_mul_replaceAdjacentExponents
    (a : Fin n →₀ ℕ) (i : AdjacentPosition n) (p q : ℕ) :
    MvPolynomial.X i.left *
        MvPolynomial.monomial (replaceAdjacentExponents a i p q) (1 : ℤ) =
      MvPolynomial.monomial (replaceAdjacentExponents a i (p + 1) q) 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    single_left_add_replaceAdjacentExponents]
  simp

/-- Multiplying by the right variable increments the replacement monomial's right exponent. -/
theorem X_right_mul_replaceAdjacentExponents
    (a : Fin n →₀ ℕ) (i : AdjacentPosition n) (p q : ℕ) :
    MvPolynomial.X i.right *
        MvPolynomial.monomial (replaceAdjacentExponents a i p q) (1 : ℤ) =
      MvPolynomial.monomial (replaceAdjacentExponents a i p (q + 1)) 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    replaceAdjacentExponents.add_right]
  simp

/-- Renaming by the adjacent transposition exchanges exactly the two adjacent
exponents. -/
theorem mapDomain_adjacentTransposition
    (a : Fin n →₀ ℕ) (i : AdjacentPosition n) :
    Finsupp.mapDomain (adjacentTransposition i) a =
      replaceAdjacentExponents a i (a i.right) (a i.left) := by
  ext j
  rw [Finsupp.mapDomain_equiv_apply]
  simp only [adjacentTransposition]
  by_cases hjleft : j = i.left
  · subst j
    simp
  · by_cases hjright : j = i.right
    · subst j
      simp
    · simp [replaceAdjacentExponents_of_ne _ _ _ _ _ hjleft hjright,
        Equiv.swap_apply_of_ne_of_ne hjleft hjright]

/-- The adjacent variable swap exchanges the two adjacent exponents of a monomial. -/
@[simp] theorem adjacentVariableSwap_monomial
    (i : AdjacentPosition n) (a : Fin n →₀ ℕ) (c : ℤ) :
    adjacentVariableSwap i (MvPolynomial.monomial a c) =
      MvPolynomial.monomial
        (replaceAdjacentExponents a i (a i.right) (a i.left)) c := by
  rw [adjacentVariableSwap, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_monomial, mapDomain_adjacentTransposition]

/-- Replacing the adjacent exponents by their original values changes no exponent. -/
theorem replaceAdjacentExponents_self
    (a : Fin n →₀ ℕ) (i : AdjacentPosition n) :
    replaceAdjacentExponents a i (a i.left) (a i.right) = a := by
  ext j
  by_cases hjleft : j = i.left
  · subst j
    simp
  · by_cases hjright : j = i.right
    · subst j
      simp
    · exact replaceAdjacentExponents_of_ne a i _ _ j hjleft hjright

/-- Divided difference of a coefficient-one monomial.  If the two relevant
exponents are equal, the result is zero; otherwise this is the usual finite
geometric-series quotient. -/
def monomialDividedDifference
    (i : AdjacentPosition n) (a : Fin n →₀ ℕ) :
    BorelPresentation.PolynomialRing n :=
  if _h : a i.right < a i.left then
    ∑ k ∈ Finset.range (a i.left - a i.right),
      MvPolynomial.monomial
        (replaceAdjacentExponents a i
          (a i.left - 1 - k) (a i.right + k)) 1
  else if _h' : a i.left < a i.right then
    -∑ k ∈ Finset.range (a i.right - a i.left),
      MvPolynomial.monomial
        (replaceAdjacentExponents a i
          (a i.left + k) (a i.right - 1 - k)) 1
  else 0

/-- The integral type-A divided-difference operator `∂ᵢ`, extended linearly
from the monomial formula. -/
def adjacentDividedDifference (i : AdjacentPosition n) :
    BorelPresentation.PolynomialRing n →ₗ[ℤ]
      BorelPresentation.PolynomialRing n :=
  (MvPolynomial.basisMonomials (Fin n) ℤ).constr ℤ
    (monomialDividedDifference i)

/-- The integral divided difference agrees with the finite formula on coefficient-one monomials. -/
@[simp] theorem adjacentDividedDifference_monomial_one
    (i : AdjacentPosition n) (a : Fin n →₀ ℕ) :
    adjacentDividedDifference i (MvPolynomial.monomial a 1) =
      monomialDividedDifference i a := by
  change adjacentDividedDifference i
      (MvPolynomial.basisMonomials (Fin n) ℤ a) = _
  exact Module.Basis.constr_basis
    (MvPolynomial.basisMonomials (Fin n) ℤ) ℤ
      (monomialDividedDifference i) a

/-- A monomial's divided difference is its coefficient times the coefficient-one formula. -/
theorem adjacentDividedDifference_monomial
    (i : AdjacentPosition n) (a : Fin n →₀ ℕ) (c : ℤ) :
    adjacentDividedDifference i (MvPolynomial.monomial a c) =
      c • monomialDividedDifference i a := by
  rw [show MvPolynomial.monomial a c =
      c • MvPolynomial.monomial a 1 by
        rw [MvPolynomial.smul_monomial]
        simp]
  rw [map_smul, adjacentDividedDifference_monomial_one]

/-- Equal adjacent exponents give zero divided difference. -/
@[simp] theorem monomialDividedDifference_equal
    (i : AdjacentPosition n) (a : Fin n →₀ ℕ)
    (h : a i.left = a i.right) :
    monomialDividedDifference i a = 0 := by
  simp [monomialDividedDifference, h]

/-- The integral divided-difference operator sends zero to zero. -/
@[simp] private theorem adjacentDividedDifference_zero
    (i : AdjacentPosition n) : adjacentDividedDifference i 0 = 0 :=
  map_zero _

private theorem replaceAdjacentExponents.single_left
    (i : AdjacentPosition n) :
    replaceAdjacentExponents (Finsupp.single i.left 1) i 0 0 = 0 := by
  ext j
  by_cases hjleft : j = i.left
  · subst j
    simp
  · by_cases hjright : j = i.right
    · subst j
      simp
    · simp [replaceAdjacentExponents_of_ne _ _ _ _ _ hjleft hjright,
        Finsupp.single_eq_of_ne hjleft]

private theorem replaceAdjacentExponents.single_right
    (i : AdjacentPosition n) :
    replaceAdjacentExponents (Finsupp.single i.right 1) i 0 0 = 0 := by
  ext j
  by_cases hjleft : j = i.left
  · subst j
    simp
  · by_cases hjright : j = i.right
    · subst j
      simp
    · simp [replaceAdjacentExponents_of_ne _ _ _ _ _ hjleft hjright,
        Finsupp.single_eq_of_ne hjright]

/-- The monomial divided difference sends the left adjacent variable to one. -/
@[simp] theorem monomialDividedDifference_left_variable
    (i : AdjacentPosition n) :
    monomialDividedDifference i (Finsupp.single i.left 1) = 1 := by
  classical
  simp [monomialDividedDifference, i.left_ne_right,
    replaceAdjacentExponents.single_left]

/-- The monomial divided difference sends the right adjacent variable to minus one. -/
@[simp] theorem monomialDividedDifference_right_variable
    (i : AdjacentPosition n) :
    monomialDividedDifference i (Finsupp.single i.right 1) = -1 := by
  classical
  simp [monomialDividedDifference, i.left_ne_right,
    replaceAdjacentExponents.single_right]

/-- The integral divided difference of the left adjacent variable is one. -/
@[simp] private theorem adjacentDividedDifference_X_left
    (i : AdjacentPosition n) :
    adjacentDividedDifference i (MvPolynomial.X i.left) = 1 := by
  rw [MvPolynomial.X, adjacentDividedDifference_monomial_one]
  exact monomialDividedDifference_left_variable i

/-- The integral divided difference of the right adjacent variable is minus one. -/
@[simp] private theorem adjacentDividedDifference_X_right
    (i : AdjacentPosition n) :
    adjacentDividedDifference i (MvPolynomial.X i.right) = -1 := by
  rw [MvPolynomial.X, adjacentDividedDifference_monomial_one]
  exact monomialDividedDifference_right_variable i

/-- The monomial divided difference vanishes on variables outside the adjacent pair. -/
theorem monomialDividedDifference_other_variable
    (i : AdjacentPosition n) (j : Fin n)
    (hjleft : j ≠ i.left) (hjright : j ≠ i.right) :
    monomialDividedDifference i (Finsupp.single j 1) = 0 := by
  classical
  have hleft : (Finsupp.single j 1) i.left = 0 :=
    Finsupp.single_eq_of_ne hjleft.symm
  have hright : (Finsupp.single j 1) i.right = 0 :=
    Finsupp.single_eq_of_ne hjright.symm
  exact monomialDividedDifference_equal i _ (hleft.trans hright.symm)

/-- The integral divided difference vanishes on variables outside the adjacent pair. -/
@[simp] private theorem adjacentDividedDifference_X_other
    (i : AdjacentPosition n) (j : Fin n)
    (hjleft : j ≠ i.left) (hjright : j ≠ i.right) :
    adjacentDividedDifference i (MvPolynomial.X j) = 0 := by
  rw [MvPolynomial.X, adjacentDividedDifference_monomial_one]
  exact monomialDividedDifference_other_variable i j hjleft hjright

end

end Schubert
