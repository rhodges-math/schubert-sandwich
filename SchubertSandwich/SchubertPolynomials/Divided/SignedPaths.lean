import SchubertSandwich.SchubertPolynomials.Divided.SignedBranches

/-! # Bounded signed monomial paths

A path records one geometric-series choice per adjacent divided difference.
Letters are executed in list order; reversing the list gives the corresponding
displayed composition of polynomial operators. Invalid branch choices reject.
-/

namespace SchubertPolynomial

open Schubert.FinPermutation

/-- Execute a fixed branch alphabet through adjacent monomial divided differences. -/
def runMonomialPath {n B : ℕ} : (steps : List (AdjacentPosition n)) →
    (Fin n → ℕ) → (Fin steps.length → Fin B) → Option (Bool × (Fin n → ℕ))
  | [], a, _ => some (false, a)
  | letter :: steps, a, choices =>
      let k := (choices 0).val
      if k < monomialBranchCount letter.left letter.right a then
        match runMonomialPath steps
            (monomialBranchExponents letter.left letter.right a k)
            (fun j => choices j.succ) with
        | none => none
        | some (negative, output) =>
            some (Bool.xor (monomialBranchNegative letter.left letter.right a) negative, output)
      else none

/-- A valid path never increases the largest input exponent. -/
theorem runMonomialPath_exponents_le {n B E : ℕ}
    (steps : List (AdjacentPosition n)) (a : Fin n → ℕ)
    (choices : Fin steps.length → Fin B) (negative : Bool) (output : Fin n → ℕ)
    (ha : ∀ i, a i ≤ E) (hrun : runMonomialPath steps a choices = some (negative, output)) :
    ∀ i, output i ≤ E := by
  induction steps generalizing a negative output with
  | nil =>
      simp only [runMonomialPath, Option.some.injEq, Prod.mk.injEq] at hrun
      exact hrun.2 ▸ ha
  | cons letter steps ih =>
      simp only [runMonomialPath] at hrun
      split at hrun
      next hk =>
        cases he : runMonomialPath steps
            (monomialBranchExponents letter.left letter.right a (choices 0).val)
            (fun j => choices j.succ) with
        | none => simp only [he, reduceCtorEq] at hrun
        | some state =>
            simp only [he, Option.some.injEq, Prod.mk.injEq] at hrun
            have hstate := ih _ (fun j => choices j.succ) state.1 state.2
              (monomialBranchExponents_le _ _ _ _ hk ha) he
            exact hrun.2 ▸ hstate
      next => contradiction

/-- Multiplication of coefficient-one exponent-vector monomials adds their exponents. -/
theorem exponentVectorMonomial_mul {R : Type*} [CommRing R] {n : ℕ}
    (a b : Fin n → ℕ) :
    exponentVectorMonomial R a * exponentVectorMonomial R b =
      exponentVectorMonomial R (a + b) := by
  have he : Finsupp.equivFunOnFinite.symm (a + b) =
      Finsupp.equivFunOnFinite.symm a + Finsupp.equivFunOnFinite.symm b := by
    ext i
    rfl
  simp only [exponentVectorMonomial, MvPolynomial.monomial_mul_monomial, one_mul, he]

end SchubertPolynomial
