import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionMulRecord
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.ScalarPowers

/-! # Powers of unreduced Gaussian fraction records -/

namespace PolynomialSystems.GaussianFraction

private theorem eq_of_fields {a b : GaussianFraction} (hr : a.real = b.real)
    (hi : a.imag = b.imag) (hd : a.denominator = b.denominator) : a = b := by
  cases a
  cases b
  simp_all only

/-- Multiplication of unreduced numerator and denominator words is associative. -/
scoped instance unreducedFractionMonoid : Monoid GaussianFraction where
  one := ofInt 1 0
  mul := mul
  mul_assoc a b c := by
    change (a.mul b).mul c = a.mul (b.mul c)
    apply eq_of_fields
    · simp only [mul]
      ring
    · simp only [mul]
      ring
    · exact Nat.mul_assoc _ _ _
  one_mul a := by
    change (ofInt 1 0).mul a = a
    apply eq_of_fields <;> simp [ofInt, mul]
  mul_one a := by
    change a.mul (ofInt 1 0) = a
    apply eq_of_fields <;> simp [ofInt, mul]

private theorem pow_succ_record (x : GaussianFraction) (j : ℕ) :
    x.pow (j + 1) = (x.pow j).mul x := by
  let z := (⟨x.real, x.imag⟩ : GaussianNumerator)
  apply eq_of_fields
  · change (z ^ (j + 1)).re = (z ^ j).re * x.real - (z ^ j).im * x.imag
    rw [_root_.pow_succ, QuadraticAlgebra.re_mul]
    change _ + (-1 : ℤ) * _ * _ = _
    ring
  · change (z ^ (j + 1)).im = (z ^ j).re * x.imag + (z ^ j).im * x.real
    rw [_root_.pow_succ, QuadraticAlgebra.im_mul]
    change _ + (0 : ℤ) * _ * _ = _
    ring
  · exact _root_.pow_succ _ _

/-- The raw power coincides with multiplication of unreduced fraction records. -/
theorem unreducedFractionMonoid_pow (x : GaussianFraction) (j : ℕ) :
    (x ^ j : GaussianFraction) = x.pow j := by
  induction j with
  | zero =>
    rw [pow_zero]
    change ofInt 1 0 = x.pow 0
    apply eq_of_fields
    · simp [pow, ofInt, QuadraticAlgebra.re_one]
    · simp [pow, ofInt, QuadraticAlgebra.im_one]
    · simp [pow, ofInt]
  | succ j ih =>
    rw [_root_.pow_succ, ih]
    exact (pow_succ_record x j).symm

end PolynomialSystems.GaussianFraction
