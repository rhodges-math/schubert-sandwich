import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.FractionPanel

/-! # Use the nonzero Taylor-panel denominator to justify exact reciprocal words -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

namespace GaussianFraction

/-- The integer squared norm tests whether the represented rational pair is nonzero. -/
theorem squaredNumeratorNorm_pos_iff (x : GaussianFraction) : 0 < x.squaredNumeratorNorm ↔
    x.value ≠ 0 := by
  have hd : (x.denominator : ℚ) ≠ 0 := by exact_mod_cast x.denominator_pos.ne'
  have hR : x.value.re = 0 ↔ x.real = 0 := by
    simp only [value, div_eq_zero_iff, hd, or_false, Int.cast_eq_zero]
  have hI : x.value.im = 0 ↔ x.imag = 0 := by
    simp only [value, div_eq_zero_iff, hd, or_false, Int.cast_eq_zero]
  constructor
  · intro h hv
    have hr : x.real = 0 := hR.mp (congrArg QuadraticAlgebra.re hv)
    have hi : x.imag = 0 := hI.mp (congrArg QuadraticAlgebra.im hv)
    simp [squaredNumeratorNorm, hr, hi] at h
  · intro hn
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    have hh := Nat.add_eq_zero_iff.mp hz
    have hr : x.real = 0 :=
      Int.natAbs_eq_zero.mp ((Nat.pow_eq_zero.mp hh.1).1)
    have hi : x.imag = 0 :=
      Int.natAbs_eq_zero.mp ((Nat.pow_eq_zero.mp hh.2).1)
    apply hn
    apply QuadraticAlgebra.ext
    · exact hR.mpr hr
    · exact hI.mpr hi

end GaussianFraction

/-- A contour panel without a left-endpoint pole may take the reciprocal of
its Taylor denominator word. -/
theorem taylorDenominatorWord_pos {p : GaussianScaledPolynomial} (left : GaussianFraction)
    {degree : ℕ} (hdeg : p.numerator.natDegree ≤ degree) (h : p.value.eval left.value ≠ 0) :
    0 < ((p.taylorCommonDenominator left degree).readCoeff 0).squaredNumeratorNorm := by
  rw [GaussianFraction.squaredNumeratorNorm_pos_iff, ← GaussianScaledPolynomial.coeff_value,
    GaussianScaledPolynomial.value_taylorCommonDenominator left hdeg, Polynomial.taylor_coeff_zero]
  exact h

end PolynomialSystems
