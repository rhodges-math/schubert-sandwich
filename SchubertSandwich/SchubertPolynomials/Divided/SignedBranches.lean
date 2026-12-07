import SchubertSandwich.SchubertPolynomials.Divided.FiniteRelations
import Mathlib.Data.Fintype.BigOperators

/-! # Signed monomial branches of a divided difference

Finite exponent vectors give a deterministic branch count and branch sign.
Each branch replaces only the two adjacent exponents. The geometric-series
formula for divided differences is their signed monomial sum.
-/

namespace SchubertPolynomial

open Schubert.FinPermutation
open scoped BigOperators

/-- The number of monomial branches at an ordered pair of positions. -/
def monomialBranchCount {n : ℕ} (i j : Fin n) (a : Fin n → ℕ) : ℕ :=
  if a j < a i then a i - a j else a j - a i

/-- A branch is negative precisely when the left exponent is smaller. -/
def monomialBranchNegative {n : ℕ} (i j : Fin n) (a : Fin n → ℕ) : Bool :=
  decide (a i < a j)

/-- The exponent vector of a chosen term in the two-variable quotient. -/
def monomialBranchExponents {n : ℕ} (i j : Fin n) (a : Fin n → ℕ) (k : ℕ) :
    Fin n → ℕ :=
  if a j < a i then
    Function.update (Function.update a i (a i - 1 - k)) j (a j + k)
  else
    Function.update (Function.update a i (a i + k)) j (a j - 1 - k)

/-- Every valid monomial branch preserves an upper bound on all exponents. -/
theorem monomialBranchExponents_le {n B : ℕ} (i j : Fin n) (a : Fin n → ℕ)
    (k : ℕ) (hk : k < monomialBranchCount i j a) (ha : ∀ q, a q ≤ B) :
    ∀ q, monomialBranchExponents i j a k q ≤ B := by
  intro q
  unfold monomialBranchExponents
  by_cases h : a j < a i
  · rw [ite_eq_left h]
    have hk' : k < a i - a j := by simpa only [monomialBranchCount, ite_eq_left h] using hk
    by_cases hqj : q = j
    · subst q
      simp only [Function.update_self]
      have := ha i
      omega
    · rw [Function.update_of_ne hqj]
      by_cases hqi : q = i
      · subst q
        simp only [Function.update_self]
        exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (ha i))
      · rw [Function.update_of_ne hqi]
        exact ha q
  · rw [ite_eq_right h]
    have hk' : k < a j - a i := by simpa only [monomialBranchCount, ite_eq_right h] using hk
    by_cases hqj : q = j
    · subst q
      simp only [Function.update_self]
      exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (ha j))
    · rw [Function.update_of_ne hqj]
      by_cases hqi : q = i
      · subst q
        simp only [Function.update_self]
        have := ha j
        omega
      · rw [Function.update_of_ne hqi]
        exact ha q

/-- The branch alphabet needs no more symbols than an upper bound on the exponents. -/
theorem monomialBranchCount_le {n B : ℕ} (i j : Fin n) (a : Fin n → ℕ)
    (ha : ∀ q, a q ≤ B) : monomialBranchCount i j a ≤ B := by
  unfold monomialBranchCount
  split_ifs
  · exact (Nat.sub_le _ _).trans (ha i)
  · exact (Nat.sub_le _ _).trans (ha j)

/-- The coefficient-one monomial represented by a finite exponent vector. -/
noncomputable def exponentVectorMonomial (R : Type*) [CommRing R] {n : ℕ}
    (a : Fin n → ℕ) : MvPolynomial (Fin n) R :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) 1

private theorem branch_finsupp {n : ℕ} (i j : Fin n) (a : Fin n → ℕ) (k : ℕ) :
    Finsupp.equivFunOnFinite.symm (monomialBranchExponents i j a k) =
      if a j < a i then
        replaceExponents (Finsupp.equivFunOnFinite.symm a) i j (a i - 1 - k) (a j + k)
      else replaceExponents (Finsupp.equivFunOnFinite.symm a) i j
        (a i + k) (a j - 1 - k) := by
  classical
  ext q
  by_cases h : a j < a i <;> by_cases hqj : q = j <;> by_cases hqi : q = i <;>
    simp [monomialBranchExponents, replaceExponents, h, hqj, hqi]

private theorem sum_range_indicator {M : Type*} [AddCommMonoid M]
    (B q : ℕ) (hq : q ≤ B) (f : ℕ → M) :
    (∑ k ∈ Finset.range B, if k < q then f k else 0) = ∑ k ∈ Finset.range q, f k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- A finite divided difference is the signed sum of its valid monomial branches. -/
theorem finiteDividedDifference_branch_sum {R : Type*} [CommRing R] {n B : ℕ}
    (letter : AdjacentPosition n) (a : Fin n → ℕ)
    (hB : monomialBranchCount letter.left letter.right a ≤ B) :
    finiteDividedDifference R letter (exponentVectorMonomial R a) =
      ∑ k : Fin B, if k.val < monomialBranchCount letter.left letter.right a then
        if monomialBranchNegative letter.left letter.right a then
          -exponentVectorMonomial R
            (monomialBranchExponents letter.left letter.right a k.val)
        else exponentVectorMonomial R
          (monomialBranchExponents letter.left letter.right a k.val)
      else 0 := by
  classical
  change variableDividedDifference R letter.left letter.right
    (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) 1) = _
  rw [variableDividedDifference_monomial_one, monomialQuotient]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    if k < monomialBranchCount letter.left letter.right a then
      if monomialBranchNegative letter.left letter.right a then
        -exponentVectorMonomial R (monomialBranchExponents letter.left letter.right a k)
      else exponentVectorMonomial R (monomialBranchExponents letter.left letter.right a k)
    else 0) B]
  by_cases h : a letter.right < a letter.left
  · have hf : (Finsupp.equivFunOnFinite.symm a) letter.right <
        (Finsupp.equivFunOnFinite.symm a) letter.left := by
      simpa only [Finsupp.coe_equivFunOnFinite_symm] using h
    rw [ite_eq_left hf]
    simp only [Finsupp.coe_equivFunOnFinite_symm, h, ite_true,
      monomialBranchCount, monomialBranchNegative,
      show ¬ a letter.left < a letter.right by omega, decide_false, Bool.false_eq_true,
      ite_false, exponentVectorMonomial, branch_finsupp]
    have hgap : a letter.left - a letter.right ≤ B := by
      simpa only [monomialBranchCount, ite_eq_left h] using hB
    rw [sum_range_indicator B (a letter.left - a letter.right) hgap]
  · by_cases h' : a letter.left < a letter.right
    · have hf : ¬ (Finsupp.equivFunOnFinite.symm a) letter.right <
          (Finsupp.equivFunOnFinite.symm a) letter.left := by
        simpa only [Finsupp.coe_equivFunOnFinite_symm] using h
      have hf' : (Finsupp.equivFunOnFinite.symm a) letter.left <
          (Finsupp.equivFunOnFinite.symm a) letter.right := by
        simpa only [Finsupp.coe_equivFunOnFinite_symm] using h'
      rw [ite_eq_right hf, ite_eq_left hf']
      simp only [Finsupp.coe_equivFunOnFinite_symm, h, h', ite_false, ite_true,
        monomialBranchCount, monomialBranchNegative,
        decide_true, exponentVectorMonomial, branch_finsupp]
      have hgap : a letter.right - a letter.left ≤ B := by
        simpa only [monomialBranchCount, ite_eq_right h] using hB
      rw [sum_range_indicator B (a letter.right - a letter.left) hgap,
        Finset.sum_neg_distrib]
    · have he : a letter.left = a letter.right := by omega
      have hf : ¬ (Finsupp.equivFunOnFinite.symm a) letter.right <
          (Finsupp.equivFunOnFinite.symm a) letter.left := by
        simpa only [Finsupp.coe_equivFunOnFinite_symm] using h
      have hf' : ¬ (Finsupp.equivFunOnFinite.symm a) letter.left <
          (Finsupp.equivFunOnFinite.symm a) letter.right := by
        simpa only [Finsupp.coe_equivFunOnFinite_symm] using h'
      rw [ite_eq_right hf, ite_eq_right hf']
      simp [monomialBranchCount, he]

end SchubertPolynomial
