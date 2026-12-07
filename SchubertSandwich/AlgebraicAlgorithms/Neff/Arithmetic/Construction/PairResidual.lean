import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.HomogeneousCompose
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.Pairing
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionTerms

/-! # The ordered coordinate-pair test as an exact integer comparison -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

/-- A rational pair uses one positive denominator for its two coordinates. -/
def pairCoordinateFraction (a b : ℤ) (c d : ℕ) (hc : 0 < c) (hd : 0 < d) : GaussianFraction :=
  ⟨a * d, b * c, c * d, Nat.mul_pos hc hd⟩

/-- Neither coordinate changes when the pair gets a shared denominator. -/
theorem pairCoordinateFraction_value (a b : ℤ) (c d : ℕ) (hc : 0 < c) (hd : 0 < d) :
    (pairCoordinateFraction a b c d hc hd).value =
      (⟨(a : ℚ) / c, (b : ℚ) / d⟩ : GaussianRational) := by
  have h₀ : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have h₁ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  apply QuadraticAlgebra.ext <;> simp only [pairCoordinateFraction, GaussianFraction.value,
    Int.cast_mul,
    Int.cast_natCast, Nat.cast_mul] <;> field_simp

end PolynomialSystems
