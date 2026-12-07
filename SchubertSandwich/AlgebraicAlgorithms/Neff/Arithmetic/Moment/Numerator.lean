import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Panel.PolynomialOperations

/-! # The exact numerator X^k times the polynomial derivative -/

namespace PolynomialSystems.GaussianScaledPolynomial

open Polynomial
open scoped Polynomial

/-- The moment numerator leaves the polynomial's shared denominator in place. -/
noncomputable def momentNumerator (p : GaussianScaledPolynomial) (moment : ℕ)
    : GaussianScaledPolynomial :=
  ⟨X ^ moment * p.numerator.derivative, p.denominator, p.denominator_pos⟩

/-- Shift the derivative by the specified moment index. -/
theorem momentNumerator_coeff (p : GaussianScaledPolynomial) (moment i : ℕ) :
    (p.momentNumerator moment).numerator.coeff i =
      if moment ≤ i then p.numerator.coeff (i - moment + 1) * ((i - moment + 1 : ℕ)
        : GaussianNumerator)
      else 0 := by
  unfold momentNumerator
  rw [coeff_X_pow_mul']
  by_cases h : moment ≤ i
  · rw [ite_eq_left h, ite_eq_left h, coeff_derivative, Nat.cast_add, Nat.cast_one]
  · rw [ite_eq_right h, ite_eq_right h]

/-- The field interpretation is the integrand's same polynomial numerator. -/
theorem momentNumerator_value (p : GaussianScaledPolynomial) (moment : ℕ) :
    (p.momentNumerator moment).value = X ^ moment * p.value.derivative := by
  simp only [momentNumerator, value, Polynomial.map_mul, Polynomial.map_pow, map_X, derivative_map,
    derivative_C_mul]
  ring

/-- A moment coefficient does not read past the shifted degree bound. -/
theorem momentNumerator_natDegree_le (p : GaussianScaledPolynomial) (moment degree : ℕ)
    (hp : p.numerator.natDegree ≤ degree) :
    (p.momentNumerator moment).numerator.natDegree ≤ moment + (degree - 1) := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X_pow]
  exact Nat.add_le_add_left ((natDegree_derivative_le _).trans (Nat.sub_le_sub_right hp _)) _

/-- The derivative introduces at most a factor of the source degree in each coefficient. -/
theorem momentNumerator_fits {p : GaussianScaledPolynomial} {degree width : ℕ}
    (hp : p.numerator.natDegree ≤ degree) (hw : p.FitsPrefix (degree + 1) width)
    (moment count : ℕ) :
    (p.momentNumerator moment).FitsPrefix count (width + degree) := by
  refine ⟨hw.1.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _)), ?_⟩
  intro i _
  rw [momentNumerator_coeff]
  by_cases hi : moment ≤ i
  · rw [ite_eq_left hi]
    by_cases hj : i - moment + 1 ≤ degree
    · refine (gaussianNumeratorNorm_mul _ _).trans ?_
      rw [gaussianNumeratorNorm_natCast, pow_add]
      exact Nat.mul_le_mul (hw.2 _ (Nat.lt_succ_of_le hj)) (hj.trans Nat.lt_two_pow_self.le)
    · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt (lt_of_not_ge hj)), zero_mul]
      exact Nat.zero_le _
  · rw [ite_eq_right hi]
    exact Nat.zero_le _

end PolynomialSystems.GaussianScaledPolynomial
