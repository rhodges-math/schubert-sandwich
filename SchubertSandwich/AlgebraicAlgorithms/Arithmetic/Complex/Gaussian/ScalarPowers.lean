import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.PolynomialWidth

/-! # Compact Gaussian fraction powers with one positive denominator -/

namespace PolynomialSystems.GaussianFraction

open Polynomial
open scoped Polynomial

/-- Retain the same numerator and denominator operation throughout an entire power. -/
def pow (a : GaussianFraction) (k : ℕ) : GaussianFraction :=
  let z := (⟨a.real, a.imag⟩ : GaussianNumerator) ^ k
  ⟨z.re, z.im, a.denominator ^ k, Nat.pow_pos a.denominator_pos⟩

private theorem pow_constant (a : GaussianFraction) (k : ℕ) :
    (GaussianScaledPolynomial.constant a).pow k = GaussianScaledPolynomial.constant (a.pow k) := by
  unfold GaussianScaledPolynomial.pow GaussianScaledPolynomial.constant pow
  congr 1
  change (C (⟨a.real, a.imag⟩ : GaussianNumerator)) ^ k =
      C ((⟨a.real, a.imag⟩ : GaussianNumerator) ^ k)
  exact (map_pow C _ _).symm

/-- The shared fraction representation evaluates to the field power. -/
@[simp] theorem value_pow (a : GaussianFraction) (k : ℕ) :
    (a.pow k).value = a.value ^ k := by
  have h := congrArg GaussianScaledPolynomial.value (pow_constant a k)
  rw [GaussianScaledPolynomial.value_pow, GaussianScaledPolynomial.value_constant,
    GaussianScaledPolynomial.value_constant, ← C_pow] at h
  exact C_injective h.symm

/-- Magnitude exponents grow linearly in the number of factors. -/
theorem fits_pow {a : GaussianFraction} {width : ℕ} (ha : a.Fits width) (k : ℕ) :
    (a.pow k).Fits (width * k) := by
  constructor
  · change gaussianNumeratorNorm ((⟨a.real, a.imag⟩ : GaussianNumerator) ^ k) ≤ _
    rw [pow_mul]
    exact (gaussianNumeratorNorm_pow _ _).trans (Nat.pow_le_pow_left ha.1 _)
  · change a.denominator ^ k ≤ _
    rw [pow_mul]
    exact Nat.pow_le_pow_left ha.2 _

end PolynomialSystems.GaussianFraction
