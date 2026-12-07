import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.Convolution
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.EncodedPowerBank

/-! # Parallel truncated powers of a modular Gaussian polynomial -/

namespace RelativizedClasses

open Polynomial
open scoped Polynomial

private theorem gaussComponent_zero {q : ℕ} (imag : Bool) :
    PolynomialSystems.QuadraticComponents.componentPolynomial imag (0 : GaussianModPolynomial q)
      = 0 := by
  ext i
  simp only [PolynomialSystems.QuadraticComponents.coeff_componentPolynomial, coeff_zero, map_zero]

private theorem gaussComponent_one {q : ℕ} (imag : Bool) :
    PolynomialSystems.QuadraticComponents.componentPolynomial imag (1 : GaussianModPolynomial q)
      = if imag then 0 else 1 := by
  ext i
  simp only [PolynomialSystems.QuadraticComponents.coeff_componentPolynomial, coeff_one]
  by_cases h : i = 0
  · subst i
    cases imag <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  · rw [ite_eq_right h, map_zero]
    cases imag
    · simp only [Bool.false_eq_true, ite_false, coeff_one, ite_eq_right h]
    · rfl

private theorem gaussianPolynomialBits_zero {q : ℕ} (i : Fin (2 * (2 ^ q * 2 ^ q))) :
    gaussianPolynomialBits (0 : GaussianModPolynomial q) i = false := by
  simp only [gaussianPolynomialBits, gaussComponent_zero, carryInputs]
  split <;> exact polynomialPrefixBits_zero _

/-- The unit polynomial occupies just the first real coefficient bit. -/
theorem gaussianPolynomialBits_one {q : ℕ} (i : Fin (2 * (2 ^ q * 2 ^ q))) :
    gaussianPolynomialBits (1 : GaussianModPolynomial q) i = decide (i.val = 0) := by
  simp only [gaussianPolynomialBits, gaussComponent_one, Bool.false_eq_true, ite_false,
    ite_true, carryInputs]
  split
  next h => exact polynomialPrefixBits_one ⟨i.val, h⟩
  next h =>
    have hi : i.val ≠ 0 := by have hN := Nat.two_pow_pos q; omega
    rw [decide_eq_false hi]
    exact polynomialPrefixBits_zero _

/-- Compute a Gaussian polynomial power with a bank of identity-padded factors. -/
abbrev gaussianPolynomialPower (q count power : ℕ) : LayerSchedule :=
  encodedPowerSchedule (2 * (2 ^ q * 2 ^ q)) count power (gaussianConvolution q) rfl
    (fun bit => decide (bit = 0))

/-- The result is exactly the fixed coefficient prefix of the Gaussian power. -/
theorem gaussianPolynomialPower_eval {q count power : ℕ} (hp : power ≤ 2 ^ count)
    (p : GaussianModPolynomial q) (i : Fin (2 * (2 ^ q * 2 ^ q))) :
    (gaussianPolynomialPower q count power).circuit.eval (gaussianPolynomialBits p) i =
      gaussianPolynomialBits (p ^ power) i :=
  encodedPowerSchedule_eval (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.two_pow_pos q)
    (Nat.two_pow_pos q)))
    hp (gaussianConvolution q) rfl rfl gaussianPolynomialBits p 0 _ gaussianPolynomialBits_one
    gaussianPolynomialBits_zero gaussianConvolution_eval i

end RelativizedClasses
