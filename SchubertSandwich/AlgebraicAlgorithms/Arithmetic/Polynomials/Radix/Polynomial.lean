import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Exponent
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Integer.GridInterpolation
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # Integer interpolation for multivariate polynomial coefficients -/

namespace PolynomialSystems

open MvPolynomial
variable {n : ℕ}

/-- Substitute separated powers of one variable so the univariate exponent is
the address of the original monomial. -/
noncomputable def radixPolynomial (base : ℕ) : MvPolynomial (Fin n) ℤ →+* Polynomial ℤ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.X ^ (base ^ i.val))

private theorem radixPolynomial_monomial (base : ℕ) (e : Fin n →₀ ℕ) (c : ℤ) :
    radixPolynomial base (monomial e c) = Polynomial.monomial (radixExponent base e) c := by
  unfold radixPolynomial
  rw [eval₂Hom_monomial, radixExponent_eq_sum, ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 1
  unfold Finsupp.prod Finsupp.sum
  simp_rw [← pow_mul, Nat.mul_comm (base ^ (_ : ℕ))]
  exact Finset.prod_pow_eq_pow_sum _ _ _

private theorem radix_digits_lt_of_mem_support {p : MvPolynomial (Fin n) ℤ} {base : ℕ}
    (hp : p.totalDegree < base) {e : Fin n →₀ ℕ} (he : e ∈ p.support) :
    ∀ i, e i < base := by
  classical
  intro i
  by_cases hi : i ∈ e.support
  · exact ((Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) hi).trans (le_totalDegree
    he)).trans_lt hp
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact (Nat.zero_le _).trans_lt hp

/-- Each original coefficient is read from its distinct radix exponent. -/
theorem coeff_radixPolynomial (base : ℕ) (hb : 1 < base) (p : MvPolynomial (Fin n) ℤ)
    (hp : p.totalDegree < base) (e : Fin n →₀ ℕ) (he : ∀ i, e i < base) :
    (radixPolynomial base p).coeff (radixExponent base e) = p.coeff e := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single e]
  · rw [radixPolynomial_monomial, Polynomial.coeff_monomial, ite_eq_left rfl]
  · intro f hf hne
    have hDiff : radixExponent base f ≠ radixExponent base e := fun h =>
      hne (radixExponent_injective hb (radix_digits_lt_of_mem_support hp hf) he h)
    rw [radixPolynomial_monomial, Polynomial.coeff_monomial]
    simp [hDiff]
  · intro he'
    rw [notMem_support_iff.mp he', map_zero, map_zero, Polynomial.coeff_zero]

/-- The radix polynomial's degree fits in the dense address space when the original total degree is
below the radix. -/
theorem natDegree_radixPolynomial_lt (base : ℕ) (hb : 1 < base) (p : MvPolynomial (Fin n) ℤ)
    (hp : p.totalDegree < base) : (radixPolynomial base p).natDegree < base ^ n := by
  have hpos : 0 < base ^ n := Nat.pow_pos (by omega)
  apply lt_of_le_of_lt _ (Nat.sub_lt hpos Nat.zero_lt_one)
  conv_lhs => rw [p.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  rw [radixPolynomial_monomial]
  exact (Polynomial.natDegree_monomial_le _).trans
    (Nat.le_sub_one_of_lt (radixExponent_lt hb e (radix_digits_lt_of_mem_support hp he)))

/-- Evaluating the substituted polynomial agrees with evaluation at the
corresponding integer powers. -/
theorem eval_radixPolynomial (base : ℕ) (p : MvPolynomial (Fin n) ℤ) (x : ℤ) :
    (radixPolynomial base p).eval x = MvPolynomial.eval (fun i => x ^ (base ^ i.val)) p := by
  let F := (Polynomial.evalRingHom x).comp (radixPolynomial base (n := n))
  have hF : F = MvPolynomial.eval (fun i : Fin n => x ^ (base ^ i.val)) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change (radixPolynomial base (C z)).eval x = MvPolynomial.eval (fun i : Fin n => x ^
        (base ^ i.val)) (C z)
      rw [radixPolynomial, eval₂Hom_C, Polynomial.eval_C, MvPolynomial.eval_C]
    · intro i
      change (radixPolynomial base (X i)).eval x = MvPolynomial.eval (fun i : Fin n => x ^
        (base ^ i.val)) (X i)
      rw [radixPolynomial, eval₂Hom_X', Polynomial.eval_pow, Polynomial.eval_X, MvPolynomial.eval_X]
  exact DFunLike.congr_fun hF p

end PolynomialSystems
