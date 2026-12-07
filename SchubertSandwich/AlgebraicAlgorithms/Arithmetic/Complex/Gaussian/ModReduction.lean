import SchubertSandwich.AlgebraicAlgorithms.Algebra.TaylorNumeratorSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.HomogTaylorPowerBank
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Arithmetic.HomogeneousPowerSum

/-! # The integer Taylor and power-sum numerators reduce to the circuit words -/

namespace RelativizedClasses

open Polynomial PolynomialSystems
open scoped Polynomial BigOperators

/-- Reduce both integer Gaussian coordinates modulo the register word base. -/
def gaussianWordReduction (q : ℕ) :
    GaussianNumerator →+* QuadraticAlgebra (ZMod (2 ^ (2 ^ q))) (-1) 0 where
  toFun z := ⟨z.re, z.im⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_one' := by
    apply QuadraticAlgebra.ext
    · change (↑(1 : ℤ) : ZMod (2 ^ (2 ^ q))) = 1
      exact Int.cast_one
    · change (↑(0 : ℤ) : ZMod (2 ^ (2 ^ q))) = 0
      exact Int.cast_zero
  map_add' p r := by apply QuadraticAlgebra.ext <;> simp
  map_mul' p r := by apply QuadraticAlgebra.ext <;> simp

/-- Modular reduction of a Gaussian numerator casts its real component to the word ring. -/
@[simp] theorem gaussianWordReduction_re (q : ℕ) (z : GaussianNumerator) :
    (gaussianWordReduction q z).re = z.re := rfl

/-- Modular reduction of a Gaussian numerator casts its imaginary component to the word ring. -/
@[simp] theorem gaussianWordReduction_im (q : ℕ) (z : GaussianNumerator) :
    (gaussianWordReduction q z).im = z.im := rfl

private theorem gaussianScalarMap (q d : ℕ) :
    ((d : ℕ) : QuadraticAlgebra (ZMod (2 ^ (2 ^ q))) (-1) 0) =
      algebraMap (ZMod (2 ^ (2 ^ q))) (QuadraticAlgebra (ZMod (2 ^ (2 ^ q))) (-1) 0) d := by
  exact (map_natCast _ d).symm

/-- The modular coefficients are exactly the reductions of the integer Taylor stream. -/
theorem taylorPowerSum_eq {p : GaussianScaledPolynomial} (a : GaussianFraction) (q : ℕ)
    {degree : ℕ} (hp : p.numerator.natDegree ≤ degree) :
    weightedPowerSumMod degree (p.numerator.map (gaussianWordReduction q)) a.denominator
      (taylorLinearBasis a.denominator (gaussianWordReduction q ⟨a.real, a.imag⟩)) =
    (p.taylorCommonDenominator a degree).numerator.map (gaussianWordReduction q) := by
  rw [← GaussianScaledPolynomial.taylorPowerBank_eq p a hp, weightedPowerSumMod,
    GaussianScaledPolynomial.taylorPowerBank, Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  let f := gaussianWordReduction q
  let D : GaussianNumerator := a.denominator
  let A : GaussianNumerator := ⟨a.real, a.imag⟩
  have hD : f D = algebraMap (ZMod (2 ^ (2 ^ q)))
      (QuadraticAlgebra (ZMod (2 ^ (2 ^ q))) (-1) 0) a.denominator :=
    (map_natCast f a.denominator).trans (gaussianScalarMap q a.denominator)
  have hlinear : (C D * X + C A).map f = taylorLinearBasis a.denominator (f A) := by
    rw [Polynomial.map_add, Polynomial.map_mul, map_C, hD, map_X, map_C]
    rfl
  rw [Polynomial.map_mul, Polynomial.map_pow, hlinear, map_C, coeff_map]
  let g := algebraMap (ZMod (2 ^ (2 ^ q))) (QuadraticAlgebra (ZMod (2 ^ (2 ^ q))) (-1) 0)
  have hC : f (p.numerator.coeff j * D ^ (degree - j)) =
      g (a.denominator ^ (degree - j)) * f (p.numerator.coeff j) := by
    rw [map_mul f, map_pow f, hD, map_pow g]
    exact mul_comm _ _
  rw [hC]

private noncomputable def powerSumOnes (q count : ℕ) : GaussianModPolynomial q :=
  ∑ j ∈ Finset.range count, monomial j 1

private theorem powerSumOnes_coeff (q count : ℕ) {j : ℕ} (hj : j < count) :
    (powerSumOnes q count).coeff j = 1 := by
  simp only [powerSumOnes, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range,
    hj, ite_true]

end RelativizedClasses
