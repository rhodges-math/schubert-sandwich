import SchubertSandwich.SchubertPolynomials.Divided.SignedPaths
import SchubertSandwich.SchubertPolynomials.Divided.FiniteWords
import Mathlib.Data.Fin.Tuple.Basic

/-! # Polynomial expansion by signed monomial paths

Summing the interpreted results of all bounded branch words gives the finite
divided-difference word. The bound on exponents makes a single fixed alphabet
sufficient at every step, while invalid choices contribute zero.
-/

namespace SchubertPolynomial

open Schubert.FinPermutation
open scoped BigOperators

/-- The signed monomial of an accepting path state, or zero for a rejected path. -/
noncomputable def monomialPathPolynomial (R : Type*) [CommRing R] {n : ℕ} :
    Option (Bool × (Fin n → ℕ)) → MvPolynomial (Fin n) R
  | none => 0
  | some (negative, a) =>
      if negative then -exponentVectorMonomial R a else exponentVectorMonomial R a

/-- Multiplying two signed monomial states adds exponents and adds signs modulo two. -/
theorem monomialPathPolynomial_mul {R : Type*} [CommRing R] {n : ℕ}
    (first second : Bool) (a b : Fin n → ℕ) :
    monomialPathPolynomial R (some (first, a)) *
        monomialPathPolynomial R (some (second, b)) =
      monomialPathPolynomial R (some (Bool.xor first second, a + b)) := by
  cases first <;> cases second <;>
    simp [monomialPathPolynomial, exponentVectorMonomial_mul]

/-- Adding a fixed sign to a path state multiplies its interpreted polynomial by that sign. -/
theorem monomialPathPolynomial_signed_bind {R : Type*} [CommRing R] {n : ℕ}
    (negative : Bool) (state : Option (Bool × (Fin n → ℕ))) :
    monomialPathPolynomial R (state.bind (fun p => some (Bool.xor negative p.1, p.2))) =
      if negative then -monomialPathPolynomial R state else monomialPathPolynomial R state := by
  cases state with
  | none => cases negative <;> simp [monomialPathPolynomial]
  | some p =>
      rcases p with ⟨sign, a⟩
      cases negative <;> cases sign <;> simp [monomialPathPolynomial]

/-- Only the all-zero exponent vector has a nonzero constant coefficient. -/
theorem constantCoeff_exponentVectorMonomial {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → ℕ) :
    MvPolynomial.constantCoeff (exponentVectorMonomial R a) = if a = 0 then 1 else 0 := by
  classical
  rw [exponentVectorMonomial, MvPolynomial.constantCoeff_monomial]
  have hzero : Finsupp.equivFunOnFinite.symm a = 0 ↔ a = 0 := by
    constructor
    · intro h
      funext i
      have hi := congrArg (fun f : Fin n →₀ ℕ => f i) h
      simpa only [Finsupp.coe_equivFunOnFinite_symm, Finsupp.zero_apply, Pi.zero_apply] using hi
    · rintro rfl
      ext i
      rfl
  exact ite_congr (propext hzero) (fun _ => rfl) (fun _ => rfl)

/-- A path's constant coefficient is its positive-acceptance indicator minus its negative one. -/
theorem constantCoeff_monomialPathPolynomial {n : ℕ}
    (state : Option (Bool × (Fin n → ℕ))) :
    MvPolynomial.constantCoeff (monomialPathPolynomial ℤ state) =
      (if state = some (false, 0) then 1 else 0) -
        (if state = some (true, 0) then 1 else 0) := by
  classical
  cases state with
  | none => simp [monomialPathPolynomial]
  | some p =>
      rcases p with ⟨negative, a⟩
      cases negative <;> by_cases ha : a = 0 <;>
        simp [monomialPathPolynomial, constantCoeff_exponentVectorMonomial, ha]

/-- Interpreting a nonempty path separates its first sign and branch test. -/
theorem monomialPathPolynomial_cons {R : Type*} [CommRing R] {n B : ℕ}
    (letter : AdjacentPosition n) (steps : List (AdjacentPosition n)) (a : Fin n → ℕ)
    (choices : Fin (letter :: steps).length → Fin B) :
    monomialPathPolynomial R (runMonomialPath (letter :: steps) a choices) =
      if (choices 0).val < monomialBranchCount letter.left letter.right a then
        if monomialBranchNegative letter.left letter.right a then
          -monomialPathPolynomial R (runMonomialPath steps
            (monomialBranchExponents letter.left letter.right a (choices 0).val)
            (fun j => choices j.succ))
        else monomialPathPolynomial R (runMonomialPath steps
          (monomialBranchExponents letter.left letter.right a (choices 0).val)
          (fun j => choices j.succ))
      else 0 := by
  simp only [runMonomialPath]
  split
  next hk =>
    cases he : runMonomialPath steps
        (monomialBranchExponents letter.left letter.right a (choices 0).val)
        (fun j => choices j.succ) with
    | none =>
        cases hsign : monomialBranchNegative letter.left letter.right a <;>
          simp [monomialPathPolynomial]
    | some state =>
        rcases state with ⟨negative, output⟩
        cases hsign : monomialBranchNegative letter.left letter.right a <;>
          cases negative <;> simp [monomialPathPolynomial]
  next => rfl

/-- Every bounded word operator is the sum of its signed branch-path monomials. -/
theorem finiteWordDividedDifference_path_sum
    {R : Type*} [CommRing R] {n B : ℕ} (steps : List (AdjacentPosition n))
    (a : Fin n → ℕ) (ha : ∀ i, a i ≤ B) :
    finiteWordDividedDifference R steps.reverse (exponentVectorMonomial R a) =
      ∑ choices : Fin steps.length → Fin B,
        monomialPathPolynomial R (runMonomialPath steps a choices) := by
  classical
  induction steps generalizing a with
  | nil => simp [runMonomialPath, monomialPathPolynomial]
  | cons letter steps ih =>
      rw [List.reverse_cons, finiteWordDividedDifference_append, LinearMap.comp_apply]
      change finiteWordDividedDifference R steps.reverse
        (finiteDividedDifference R letter (exponentVectorMonomial R a)) = _
      rw [finiteDividedDifference_branch_sum letter a (monomialBranchCount_le _ _ _ ha),
        map_sum]
      have hsum := (Fin.consEquiv (fun _ : Fin (steps.length + 1) => Fin B)).sum_comp
        (fun choices => monomialPathPolynomial R
          (runMonomialPath (letter :: steps) a choices))
      simp only [Fintype.sum_prod_type] at hsum
      refine Eq.trans ?_ hsum
      apply Finset.sum_congr rfl
      intro k _
      change _ = ∑ tail : Fin steps.length → Fin B,
        monomialPathPolynomial R (runMonomialPath (letter :: steps) a (Fin.cons k tail))
      by_cases hk : k.val < monomialBranchCount letter.left letter.right a
      · rw [ite_eq_left hk]
        have hnext := monomialBranchExponents_le letter.left letter.right a k.val hk ha
        by_cases hsign : monomialBranchNegative letter.left letter.right a = true
        · rw [ite_eq_left hsign, map_neg, ih _ hnext]
          simp only [monomialPathPolynomial_cons, Fin.cons_zero, Fin.cons_succ,
            ite_eq_left hk, ite_eq_left hsign]
          rw [Finset.sum_neg_distrib]
        · rw [ite_eq_right hsign, ih _ hnext]
          simp only [monomialPathPolynomial_cons, Fin.cons_zero, Fin.cons_succ,
            ite_eq_left hk, ite_eq_right hsign]
      · rw [ite_eq_right hk, map_zero]
        simp only [monomialPathPolynomial_cons, Fin.cons_zero, Fin.cons_succ,
          ite_eq_right hk, Finset.sum_const_zero]

end SchubertPolynomial
