import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.TestBank.Components
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.TestBank.AtomInputs
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.Chart.SubstitutionRead
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.ShapeDirectory

/-! # Exact dense coefficients of all the projected sampling tests -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private noncomputable def samplingCoordinateWord {q b n : ℕ} (base : ℕ)
    (u : Option (Fin n) → Polynomial (MvPolynomial (Fin b) ℤ)) (i : ℕ) : (Word q)[X] :=
  if hi : i < n + 1 then samplingChartWordHom q b base (u ((liftCoordinateEquiv n).symm ⟨i, hi⟩))
  else 0

private theorem samplingCoordinateWord_at {q b n : ℕ} (base : ℕ)
    (u : Option (Fin n) → Polynomial (MvPolynomial (Fin b) ℤ)) (i : Option (Fin n)) :
    samplingCoordinateWord (q := q) base u (liftCoordinateEquiv n i).val = samplingChartWordHom q b
      base (u i) := by
  rw [samplingCoordinateWord, dite_eq_left (liftCoordinateEquiv n i).isLt, Equiv.symm_apply_apply]

/-- The leading parameter prefix and every target row contain the exact sampling polynomials. -/
theorem samplingTestBank_prefix {source : LayerSchedule} {q b m n d base : ℕ}
    (hb : 1 < base) (hd : d < base) (hSpace : base ^ n ≤ 2 ^ q)
    (hFactors : (n + 1) * (d + 1) + 1 ≤ 2 ^ q) (hRows : m ≤ 2 ^ q)
    (hCount : base ^ (b + 1) ≤ 2 ^ q) (hOrder : 1 < 2 ^ q)
    (input : Fin source.literalCount → Bool)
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
      polynomialPrefixBits (samplingChartWordHom q b base (sampleParameterPolynomial g s)) bit) :
    let W := 2 ^ q * 2 ^ q
    let atom := samplingChartAtomRoute q m (base ^ n) (base ^ b) base raw
    let S := samplingTestBank source q n (base ^ (b + 1)) base d m atom coord parameter
    (∀ bit : Fin W, S.contents input S.depth bit.val =
      polynomialPrefixBits (samplingChartWordHom q b base (sampleParameterPolynomial g s)) bit) ∧
    (∀ (t : SamplingTestTarget m) (bit : Fin W), S.contents input S.depth
      ((((samplingTargetOrdinal m).index t).val + 1) * W + bit.val) =
        polynomialPrefixBits (samplingChartWordHom q b base (samplingTestPolynomial g s t))
          bit) := by
  intro W atom S
  let count := base ^ (b + 1)
  let read := source.contents input source.depth
  let u := sampleChartCoordinates g s
  let p := sampleParameterPolynomial g s
  let F := samplingChartWordHom q b base
  let coefficients (r i : ℕ) := F (Polynomial.C (samplingChartAtomCoefficient base g r i))
  let coordinate := samplingCoordinateWord (q := q) base u
  have ha (row term : Fin (2 ^ q)) (bit : Fin W) :
      (atom row.val term.val bit.val).eval read = polynomialPrefixBits (coefficients row.val
        term.val) bit :=
    samplingChartAtomRoute_prefix hb g hDegree raw read hRaw row term bit
  have hU (i : Option (Fin n)) : coordinate (liftCoordinateEquiv n i).val = F (u i) :=
    samplingCoordinateWord_at base u i
  have hc (i : Fin (n + 1)) (bit : Fin W) :
      (coord i.val bit.val).eval read = polynomialPrefixBits (coordinate i.val) bit := by
    let j := (liftCoordinateEquiv n).symm i
    have h : liftCoordinateEquiv n j = i := (liftCoordinateEquiv n).apply_symm_apply i
    have hi := hCoord j
    simpa only [h] using (show (coord (liftCoordinateEquiv n j).val bit.val).eval read =
      polynomialPrefixBits (coordinate (liftCoordinateEquiv n j).val) bit from by
        rw [hU]; exact hi bit)
  obtain ⟨h0, h1, h2, h3⟩ := samplingTestBank_components (q := q) (n := n) (count := count)
    (base := base) (degree := d) input hRows coefficients coordinate (polynomialPrefixBits
      (F p)) ha hc hParam
  refine ⟨h0, ?_⟩
  intro target bit
  rcases target with _ | (_ | i)
  · have hDerivative := samplingTestDerivative_prefix hb p hParameter hCount hOrder bit
    rw [samplingTargetOrdinal_none, Nat.zero_add, Nat.one_mul, samplingTestPolynomial]
    exact (h1 bit).trans hDerivative
  · have hDenom : coordinate 0 = F (u none) := hU none
    rw [samplingTargetOrdinal_denominator, samplingTestPolynomial]
    exact (h2 bit).trans (congrArg (fun p => polynomialPrefixBits p bit) hDenom)
  · have hCoeff (e : TruncatedExponent (Fin n) d) :
        coefficients i.val (radixExponent base e.val) = F (Polynomial.C ((g i).coeff e.val)) := by
      have he (j : Fin n) : e.val j < base := (truncatedExponent_coordinate_le e j).trans_lt hd
      exact congrArg (fun c => F (Polynomial.C c)) (samplingChartAtomCoefficient_at hb g i e.val he)
    have hChart := chartSubstitutionSchedule_chart hb hd hSpace hFactors F (g i) u coefficients
      coordinate
      (i.castLE hRows) hCoeff hU bit
    rw [samplingTargetOrdinal_atom, samplingTestPolynomial, sampleChartTest]
    exact (h3 i bit).trans hChart

end RelativizedClasses
