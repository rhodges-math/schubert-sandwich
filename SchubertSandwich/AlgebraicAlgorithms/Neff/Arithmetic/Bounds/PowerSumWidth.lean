import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Arithmetic.HomogeneousPowerSum
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.PolynomialWidth

/-! # Signed-word bounds for the denominator-cleared geometric sum -/

namespace PolynomialSystems.GaussianScaledPolynomial

open Polynomial Finset
open scoped Polynomial BigOperators

private theorem homogeneousPowerTerm_bound {p : GaussianScaledPolynomial}
    {count width : ℕ} (hp : p.FitsPrefix count width) {i : ℕ} (hi : i < count)
    {j order : ℕ} (hj : j ≤ order) :
    gaussianNumeratorNorm
      ((C ((p.denominator ^ (order - j) : ℕ) : GaussianNumerator) * p.numerator ^ j).coeff i) ≤
      2 ^ ((width + count) * order) := by
  have hD : p.denominator ^ (order - j) ≤ 2 ^ (width * (order - j)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hp.1 _
  have hP : gaussianNumeratorNorm ((p.numerator ^ j).coeff i) ≤ 2 ^ ((width + count) * j) :=
    (fitsPrefix_pow hp j).2 i hi
  rw [coeff_C_mul]
  refine (gaussianNumeratorNorm_mul _ _).trans ?_
  rw [gaussianNumeratorNorm_natCast]
  have h := Nat.mul_le_mul hD hP
  rw [← pow_add] at h
  refine h.trans (Nat.pow_le_pow_right (by decide) ?_)
  calc
    _ ≤ (width + count) * (order - j) + (width + count) * j :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _
    _ = _ := by rw [← Nat.mul_add, Nat.sub_add_cancel hj]

/-- The common-denominator sum has the same leading width exponent as the largest power. -/
theorem fitsPrefix_powerSum {p : GaussianScaledPolynomial} {count width : ℕ}
    (hp : p.FitsPrefix count width) (order : ℕ) :
    (p.powerSum order).FitsPrefix count ((width + count) * order + order) := by
  constructor
  · change p.denominator ^ order ≤ _
    have h := (fitsPrefix_pow hp order).1
    exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  · intro i hi
    simp only [powerSum, finsetSum_coeff]
    refine (gaussianNumeratorNorm_sum _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ range (order + 1), 2 ^ ((width + count) * order) :=
        Finset.sum_le_sum fun _ hj => homogeneousPowerTerm_bound hp hi (Nat.le_of_lt_succ
          (mem_range.mp hj))
      _ = (order + 1) * 2 ^ ((width + count) * order) := by simp
      _ ≤ 2 ^ order * 2 ^ ((width + count) * order) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := order)))
      _ = _ := by rw [← pow_add, Nat.add_comm]

end PolynomialSystems.GaussianScaledPolynomial
