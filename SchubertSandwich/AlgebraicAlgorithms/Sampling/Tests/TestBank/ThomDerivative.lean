import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.TestBank.Derivative
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.Chart.HasseResources

/-! # Exact ordinary derivatives for every bounded chart order -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem chartHasseNumerator_dvd (p : Polynomial ℤ) (count base order address : ℕ) :
    (order.factorial : ℤ) ∣ chartHasseNumerator p count base order address := by
  unfold chartHasseNumerator
  split
  · rw [nsmul_eq_mul, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]
    exact dvd_mul_right _ _
  · exact dvd_zero _

/-- Before factorial division the Hasse circuit already computes the ordinary derivative. -/
theorem chartHasseNumerator_ordinary {b base : ℕ} (hb : 1 < base)
    (p : Polynomial (MvPolynomial (Fin b) ℤ)) (hp : (flattenUnivariate b p).totalDegree < base)
    (order address : ℕ) :
    chartHasseNumerator (radixPolynomial base (flattenUnivariate b p)) (base ^ (b + 1)) base
      order address =
      (radixPolynomial base (flattenUnivariate b ((Polynomial.derivative^[order]) p))).coeff
        address := by
  let P := radixPolynomial base (flattenUnivariate b p)
  let C := chartHasseNumerator P (base ^ (b + 1)) base order address
  have hDiv : (order.factorial : ℤ) ∣ C := chartHasseNumerator_dvd P _ base order address
  have hQ := chartHasseQuotient_radixCoeff hb p hp order address
  have hScale : order.factorial • Polynomial.hasseDeriv order p = (Polynomial.derivative^[order])
    p := by
    simpa only [LinearMap.smul_apply] using congrFun
      (Polynomial.factorial_smul_hasseDeriv (R := MvPolynomial (Fin b) ℤ) (k := order)) p
  have hO' : (order.factorial : ℤ) *
      (radixPolynomial base (flattenUnivariate b (Polynomial.hasseDeriv order p))).coeff address =
      (radixPolynomial base (flattenUnivariate b ((Polynomial.derivative^[order]) p))).coeff
        address := by
    rw [← hScale, map_nsmul, map_nsmul, Polynomial.coeff_smul, nsmul_eq_mul]
  change C = _
  calc
    _ = C / (order.factorial : ℤ) * (order.factorial : ℤ) := (Int.ediv_mul_cancel hDiv).symm
    _ = _ := by
      change chartHasseNumerator P _ base order address / (order.factorial : ℤ) * _ = _
      rw [show chartHasseNumerator P (base ^ (b + 1)) base order address / (order.factorial : ℤ)
        = _ from hQ,
        mul_comm]
      exact hO'

/-- The full prefix of an order circuit is the corresponding ordinary derivative. -/
theorem samplingThomDerivative_prefix {q b base order : ℕ} (hb : 1 < base)
    (p : Polynomial (MvPolynomial (Fin b) ℤ)) (hp : (flattenUnivariate b p).totalDegree < base)
    (hCount : base ^ (b + 1) ≤ 2 ^ q) (hOrder : order < 2 ^ q) (position : Fin (2 ^ q * 2 ^ q)) :
    let D := chartHasseNumeratorSchedule q (base ^ (b + 1)) base order
    let input := polynomialPrefixBits (radixWordPolynomial (q := q) base (flattenUnivariate b p))
    D.contents input D.depth position.val =
      polynomialPrefixBits (radixWordPolynomial (q := q) base
        (flattenUnivariate b ((Polynomial.derivative^[order]) p))) position := by
  intro D input
  let P := radixPolynomial base (flattenUnivariate b p)
  let f := Int.castRingHom (Word q)
  have hDeg : (P.map f).natDegree < 2 ^ q :=
    Polynomial.natDegree_map_le.trans_lt ((natDegree_radixPolynomial_lt base hb _ hp).trans_le
      hCount)
  obtain ⟨j, bit, h⟩ := exists_block_address position
  have hPosition : position = polynomialPrefixAddress j bit := Fin.ext h
  rw [hPosition, ← D.eval_eq_contents, chartHasseNumeratorSchedule_eval _ hDeg _ _ _ hOrder,
    chartHasseNumerator_map, chartHasseNumerator_ordinary hb p hp, polynomialPrefixBits_at,
    Polynomial.coeff_map]

end RelativizedClasses
