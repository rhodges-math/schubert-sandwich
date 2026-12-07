import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.TestBank.ThomTargets
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.TestBank.ThomDirectory

/-! # Compute every chart test and every parameter derivative in one bank -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The composed bank exposes the exact logical root-test polynomial at its physical address. -/
theorem samplingThomTestBank_prefix {source : LayerSchedule} {q b m n d base : ℕ}
    (hb : 1 < base) (hd : d < base) (hSpace : base ^ n ≤ 2 ^ q)
    (hFactors : (n + 1) * (d + 1) + 1 ≤ 2 ^ q) (hRows : m ≤ 2 ^ q)
    (hCount : base ^ (b + 1) ≤ 2 ^ q) (hOrder : 1 < 2 ^ q)
    (hOrders : sampleFactorBound n d + 1 ≤ 2 ^ q) (input : Fin source.literalCount → Bool)
    (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ)) (s : SamplingShape m n d)
    (hDegree : ∀ (row : Fin m) (e : Fin n →₀ ℕ), ((g row).coeff e).totalDegree < base)
    (hParameter : (flattenUnivariate b (sampleParameterPolynomial g s)).totalDegree < base)
    (raw : ℕ → ℕ → ℕ → ℕ → AddressedGate) (coord : ℕ → ℕ → AddressedGate)
    (parameter : ℕ → AddressedGate)
    (hRaw : ∀ (row : Fin m) (e : Fin n →₀ ℕ), (∀ i, e i < base) →
      ∀ (f : Fin b →₀ ℕ), (∀ i, f i < base) → ∀ bit : Fin (2 ^ q),
        (raw row.val (radixExponent base e) (radixExponent base f) bit.val).eval
          (source.contents input source.depth) = modularBit (((g row).coeff e).coeff f
            : Word q) bit)
    (hCoord : ∀ (i : Option (Fin n)) (bit : Fin (2 ^ q * 2 ^ q)),
      (coord (liftCoordinateEquiv n i).val bit.val).eval (source.contents input source.depth) =
        polynomialPrefixBits (samplingChartWordHom q b base (sampleChartCoordinates g s i)) bit)
    (hParam : ∀ bit : Fin (2 ^ q * 2 ^ q), (parameter bit.val).eval (source.contents input
      source.depth) =
      polynomialPrefixBits (samplingChartWordHom q b base (sampleParameterPolynomial g s)) bit)
    (t : SamplingRootTest m n d) (bit : Fin (2 ^ q * 2 ^ q)) :
    let S := samplingThomTestBank source q b m n d base raw coord parameter
    S.contents input S.depth (samplingThomTargetAddress q t bit.val) =
      polynomialPrefixBits (samplingChartWordHom q b base (samplingRootTestPolynomial g s
        t)) bit := by
  let atom := samplingChartAtomRoute q m (base ^ n) (base ^ b) base raw
  let B := samplingTestBank source q n (base ^ (b + 1)) base d m atom coord parameter
  obtain ⟨hP, hT⟩ := samplingTestBank_prefix hb hd hSpace hFactors hRows hCount hOrder input
    g s hDegree
    hParameter raw coord parameter hRaw hCoord hParam
  exact samplingThomBank_rootTest (source := B) hb hCount hOrders input g s hParameter hP hT t bit

end RelativizedClasses
