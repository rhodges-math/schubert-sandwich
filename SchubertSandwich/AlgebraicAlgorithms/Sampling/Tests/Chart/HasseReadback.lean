import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.Chart.HasseCoefficients
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.Chart.HasseSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Convolution

/-! # Exact flattened chart coefficient readback, including the padded rows -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The entire flat output uses the same radix layout as the original chart polynomial. -/
theorem chartRadixHasseSchedule_eval_flattened {q b base order width coefficientWidth : ℕ}
    (hb : 1 < base) (p : Polynomial (MvPolynomial (Fin b) ℤ))
    (hp : (flattenUnivariate b p).totalDegree < base) (hCount : base ^ (b + 1) ≤ 2 ^ q)
    (hCoeff : ∀ i,
      ((radixPolynomial base (flattenUnivariate b p)).coeff i).natAbs ≤ 2 ^ coefficientWidth)
    (hOrder : order < 2 ^ q) (hWidth : hasseOperandBound base order coefficientWidth ≤ width)
    (hCapacity : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    (d bit : Fin (2 ^ q)) :
    (chartRadixHasseSchedule q (base ^ (b + 1)) base order width).circuit.eval
      (polynomialPrefixBits (radixWordPolynomial (q := q) base (flattenUnivariate b p)))
      (polynomialPrefixAddress d bit) =
    polynomialPrefixBits (radixWordPolynomial (q := q) base
      (flattenUnivariate b (Polynomial.hasseDeriv order p))) (polynomialPrefixAddress d bit) := by
  let P := radixPolynomial base (flattenUnivariate b p)
  have hDeg : P.natDegree < 2 ^ q := (natDegree_radixPolynomial_lt base hb _ hp).trans_le hCount
  refine (chartRadixHasseSchedule_eval_of_bounds (count := base ^ (b + 1))
    P hDeg hCoeff hOrder hWidth hCapacity d bit).trans ?_
  rw [polynomialPrefixBits_at]
  change _ = modularBit (((radixPolynomial base (flattenUnivariate b (Polynomial.hasseDeriv
    order p))).map
    (Int.castRingHom (Word q))).coeff d.val) bit
  rw [chartHasseQuotient_radixCoeff hb p hp, Polynomial.coeff_map]
  rfl

end RelativizedClasses
