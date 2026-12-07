import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.Chart.HasseReadback

/-! # The ordinary parameter derivative in a sampling test bank -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The low-digit derivative needs no factorial division at order one. -/
theorem samplingTestDerivative_prefix {q b base : ℕ} (hb : 1 < base)
    (p : Polynomial (MvPolynomial (Fin b) ℤ)) (hp : (flattenUnivariate b p).totalDegree < base)
    (hCount : base ^ (b + 1) ≤ 2 ^ q) (hOrder : 1 < 2 ^ q) (position : Fin (2 ^ q * 2 ^ q)) :
    let D := chartHasseNumeratorSchedule q (base ^ (b + 1)) base 1
    let input := polynomialPrefixBits (radixWordPolynomial (q := q) base (flattenUnivariate b p))
    D.contents input D.depth position.val =
      polynomialPrefixBits (radixWordPolynomial (q := q) base (flattenUnivariate b p.derivative))
        position := by
  intro D input
  let P := radixPolynomial base (flattenUnivariate b p)
  let f := Int.castRingHom (Word q)
  have hDeg : (P.map f).natDegree < 2 ^ q :=
    Polynomial.natDegree_map_le.trans_lt ((natDegree_radixPolynomial_lt base hb _ hp).trans_le
      hCount)
  obtain ⟨j, bit, h⟩ := exists_block_address position
  have hPosition : position = polynomialPrefixAddress j bit := Fin.ext h
  have hDeriv : chartHasseNumerator P (base ^ (b + 1)) base 1 j.val =
      (radixPolynomial base (flattenUnivariate b p.derivative)).coeff j.val := by
    simpa only [P, Nat.factorial_one, Nat.cast_one, Int.ediv_one, Polynomial.hasseDeriv_one] using
      chartHasseQuotient_radixCoeff hb p hp 1 j.val
  rw [hPosition, ← D.eval_eq_contents, chartHasseNumeratorSchedule_eval _ hDeg _ _ _ hOrder,
    chartHasseNumerator_map, hDeriv, polynomialPrefixBits_at, Polynomial.coeff_map]

end RelativizedClasses
