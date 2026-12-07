import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Arithmetic.HomogeneousTaylor

/-! # The Taylor shift as a bank of powers of one linear polynomial -/

namespace PolynomialSystems.GaussianScaledPolynomial

open Polynomial Finset
open scoped Polynomial BigOperators

private theorem coeff_linear_pow {R : Type*} [CommSemiring R] (a b : R) (j i : ℕ) :
    ((C b * X + C a) ^ j).coeff i = b ^ i * a ^ (j - i) * (j.choose i : R) := by
  rw [add_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, mul_pow, ← C_eq_natCast, ← C_pow, mul_assoc, ← C_mul,
    coeff_C_mul, coeff_mul_C]
  rw [Finset.sum_eq_single i, coeff_X_pow_self]
  · ring
  · intro k _ hk
    simp [coeff_X_pow, Ne.symm hk]
  · intro hi
    have h : j < i := Nat.lt_of_succ_le (Nat.le_of_not_gt (fun h => hi (mem_range.mpr h)))
    rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero]
    simp

/-- The homogeneous shift can load all powers of a single linear polynomial in parallel. -/
noncomputable def taylorPowerBank (p : GaussianScaledPolynomial) (a : GaussianFraction)
    (degree : ℕ) : GaussianNumerator[X] :=
  let d := (a.denominator : GaussianNumerator)
  let A := (⟨a.real, a.imag⟩ : GaussianNumerator)
  ∑ k ∈ range (degree + 1),
    C (p.numerator.coeff k * d ^ (degree - k)) * (C d * X + C A) ^ k

private theorem range_shift_taylor (p : GaussianScaledPolynomial) (a : GaussianFraction)
    {degree i : ℕ} (hi : i ≤ degree) (hp : p.numerator.natDegree ≤ degree) :
    (∑ k ∈ range (degree + 1 - i),
      (((k + i).choose i : ℕ) : GaussianNumerator) *
      p.numerator.coeff (k + i) * (⟨a.real, a.imag⟩ : GaussianNumerator) ^ k *
      ((a.denominator ^ (degree - k) : ℕ) : GaussianNumerator)) =
    p.taylorNumeratorCoeff a degree i := by
  unfold taylorNumeratorCoeff
  apply Finset.sum_subset (Finset.range_subset_range.mpr (Nat.sub_le _ _))
  intro k _ hk
  have hki : degree < k + i := by
    have h := not_lt.mp (show ¬ k < degree + 1 - i from fun h => hk (mem_range.mpr h))
    omega
  rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hki), mul_zero, zero_mul, zero_mul]

/-- Each output coefficient is the same integer numerator as in the dense Taylor formula. -/
theorem taylorPowerBank_eq (p : GaussianScaledPolynomial) (a : GaussianFraction)
    {degree : ℕ} (hp : p.numerator.natDegree ≤ degree) :
    p.taylorPowerBank a degree = (p.taylorCommonDenominator a degree).numerator := by
  let d := (a.denominator : GaussianNumerator)
  let A := (⟨a.real, a.imag⟩ : GaussianNumerator)
  apply Polynomial.ext
  intro i
  simp only [taylorPowerBank, finsetSum_coeff, coeff_C_mul, coeff_linear_pow,
    taylorCommonDenominator_coeff]
  by_cases hi : i ≤ degree
  · rw [ite_eq_left hi, ← range_shift_taylor p a hi hp]
    have hsum : degree + 1 = i + (degree + 1 - i) := by omega
    conv_lhs =>
      rw [hsum, Finset.sum_range_add]
    have hzero : (∑ j ∈ range i, p.numerator.coeff j * d ^ (degree - j) *
        (d ^ i * A ^ (j - i) * (j.choose i : GaussianNumerator))) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Nat.choose_eq_zero_of_lt (mem_range.mp hj), Nat.cast_zero, mul_zero, mul_zero]
    change (∑ j ∈ range i, p.numerator.coeff j * d ^ (degree - j) *
        (d ^ i * A ^ (j - i) * (j.choose i : GaussianNumerator))) + _ = _
    rw [hzero, zero_add]
    apply Finset.sum_congr rfl
    intro k hk
    have hki := mem_range.mp hk
    have he : degree - (i + k) + i = degree - k := by omega
    have hsub : i + k - i = k := by omega
    rw [hsub, Nat.cast_pow]
    calc
      p.numerator.coeff (i + k) * d ^ (degree - (i + k)) *
          (d ^ i * A ^ k * ((i + k).choose i : GaussianNumerator)) =
        ((i + k).choose i : GaussianNumerator) * p.numerator.coeff (i + k) *
          A ^ k * (d ^ (degree - (i + k)) * d ^ i) := by ring
      _ = _ := by rw [← pow_add, he, Nat.add_comm i k]
  · rw [ite_eq_right hi]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := mem_range.mp hj
    rw [Nat.choose_eq_zero_of_lt (by omega : j < i), Nat.cast_zero, mul_zero, mul_zero]

end PolynomialSystems.GaussianScaledPolynomial
