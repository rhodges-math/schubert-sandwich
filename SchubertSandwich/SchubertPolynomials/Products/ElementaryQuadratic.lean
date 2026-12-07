import SchubertSandwich.SchubertPolynomials.Coinvariants.Divisors
import Mathlib.Tactic.Ring

/-! # The quadratic elementary polynomial in an initial interval

Twice the sum of pairwise products is the square of the initial variable
sum minus the sum of the variable squares. This identity expresses the
two-box column operator using divisor multiplication matrices.
-/

namespace SchubertPolynomial

open MvPolynomial
open scoped Classical BigOperators

/-- Twice the pairwise products of an ordered finite family is its squared sum
minus the sum of its squares. -/
theorem two_mul_sum_pair_products
    {ι R : Type*} [Fintype ι] [LinearOrder ι] [CommRing R] (x : ι → R) :
    2 * (∑ i, ∑ j, if i < j then x i * x j else 0) =
      (∑ i, x i) ^ 2 - ∑ i, (x i) ^ 2 := by
  have hterm (i j : ι) : x i * x j =
      (if i < j then x i * x j else 0) +
        (if j < i then x i * x j else 0) +
        (if i = j then (x i) ^ 2 else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp only [h, not_lt_of_gt h, ne_of_lt h, ite_true, ite_false, add_zero]
    · subst j
      simp only [lt_self_iff_false, ite_false, ite_true, zero_add, pow_two]
    · simp only [h, not_lt_of_gt h, ne_of_gt h, ite_true, ite_false, zero_add, add_zero]
  have hreverse :
      (∑ i, ∑ j, if j < i then x i * x j else 0) =
        ∑ i, ∑ j, if i < j then x i * x j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp only [mul_comm]
  have hsquare : (∑ i, x i) ^ 2 =
      (∑ i, ∑ j, if i < j then x i * x j else 0) +
        (∑ i, ∑ j, if i < j then x i * x j else 0) + ∑ i, (x i) ^ 2 := by
    rw [pow_two, Fintype.sum_mul_sum]
    have hdouble : (∑ i, ∑ j, x i * x j) =
        ∑ i, ∑ j, ((if i < j then x i * x j else 0) +
          (if j < i then x i * x j else 0) + (if i = j then (x i) ^ 2 else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact hterm i j
    rw [hdouble]
    simp only [Finset.sum_add_distrib]
    rw [hreverse]
    simp
  rw [hsquare]
  ring

/-- The elementary quadratic polynomial in the variables through a zero-based cut. -/
noncomputable def finiteColumnPolynomial (R : Type*) [CommRing R] {n : ℕ} (cut : Fin (n - 1)) :
    MvPolynomial (Fin n) R :=
  ∑ pair : Fin n × Fin n,
    if pair.1 < pair.2 ∧ pair.2.val ≤ cut.val then X pair.1 * X pair.2 else 0

/-- The elementary quadratic class in the finite coinvariant ring. -/
noncomputable def coinvariantColumn (R : Type*) [CommRing R] {n : ℕ} (cut : Fin (n - 1)) :
    Coinvariant R n :=
  Ideal.Quotient.mk (symmetricIdeal R n) (finiteColumnPolynomial R cut)

/-- The initial elementary quadratic polynomial is determined by the initial sum and squares. -/
theorem two_mul_finiteColumnPolynomial {R : Type*} [CommRing R] {n : ℕ}
    (cut : Fin (n - 1)) :
    2 * finiteColumnPolynomial R cut = (finiteInitialSum R n (cut.val + 1)) ^ 2 -
      ∑ i : Fin n, if i.val ≤ cut.val then (X i : MvPolynomial (Fin n) R) ^ 2 else 0 := by
  let x : Fin n → MvPolynomial (Fin n) R := fun i =>
    if i.val ≤ cut.val then X i else 0
  have hsum : (∑ i, x i) = finiteInitialSum R n (cut.val + 1) := by
    simp only [x, finiteInitialSum, Nat.lt_succ_iff]
  have hpairs : (∑ i, ∑ j, if i < j then x i * x j else 0) =
      finiteColumnPolynomial R cut := by
    rw [finiteColumnPolynomial, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [x]
    by_cases hij : i < j <;> by_cases hi : i.val ≤ cut.val <;>
      by_cases hj : j.val ≤ cut.val <;> simp only [hij, hi, hj, ite_true,
        ite_false, and_true, and_false, mul_zero, zero_mul]
    have := show i.val < j.val from hij
    omega
  have hsquares : (∑ i, (x i) ^ 2) =
      ∑ i : Fin n, if i.val ≤ cut.val then (X i : MvPolynomial (Fin n) R) ^ 2 else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [x]
    split_ifs <;> simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have h := two_mul_sum_pair_products x
  rw [hsum, hpairs, hsquares] at h
  exact h

/-- The same quadratic identity holds for the corresponding coinvariant classes. -/
theorem two_mul_coinvariantColumn {R : Type*} [CommRing R] {n : ℕ}
    (cut : Fin (n - 1)) :
    2 * coinvariantColumn R cut = (coinvariantDivisor R cut) ^ 2 -
      ∑ i : Fin n, if i.val ≤ cut.val then
        (Ideal.Quotient.mk (symmetricIdeal R n) (X i)) ^ 2 else 0 := by
  have h := congrArg (Ideal.Quotient.mk (symmetricIdeal R n))
    (two_mul_finiteColumnPolynomial (R := R) cut)
  simpa only [map_mul, map_ofNat, map_pow, map_sub, map_sum, apply_ite,
    map_zero, coinvariantColumn, coinvariantDivisor] using h

end SchubertPolynomial
