import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.OriginalChartWorker

/-! # The three decoded branches produce the original projection family -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Flat (b : ℕ) := MvPolynomial (Fin b) ℤ
private abbrev Wd (q : ℕ) := 2 ^ q * 2 ^ q

/-- The three alternatives share their input chart and coefficient prefix. -/
theorem originalChartWorker_prefix {S : LayerSchedule} {q n b m d t L B W base : ℕ}
    (g : Fin m → MvPolynomial (Fin n) (Flat b)) (s : SamplingShape m n d)
    (hd : 1 < d) (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hD : WithinExponent L d)
    (hGd : ∀ j, (g j).totalDegree ≤ d - 1)
    (hGB : ∀ j, (mvTotalDegreeMeasure (Fin b) ℤ).mvCoeffDegree (g j) ≤ B)
    (hGW : ∀ j, ((intMagnitudeMeasure.mvCoefficients (Fin b)).mvCoefficients (Fin n)).weight
      (g j) ≤ 2 ^ W)
    (capacity : SamplingOriginalGramCapacity n b d t L B W base q)
    (input : Fin S.literalCount → Bool)
    (hRead : OriginalChartRead (q := q) base g s (S.contents input S.depth))
    (a : SamplingProjectionAddress m n d) (hDegree : (samplingProjectionTest g s a).totalDegree
      < base)
    (bit : Fin (Wd q)) :
    let width := integerGridDeterminantWidth (base ^ (b + 1)) (samplingOriginalGramSampleBits
      n b d t L W base)
    let T := originalChartWorker S q b m base (2 ^ samplingTarskiAddressExponent n d) width a.fields
    let args := fun i : Fin T.literalCount => input (Fin.cast
      (originalChartWorker_literalCount S q b m base (2 ^ samplingTarskiAddressExponent n d)
        width a.fields) i)
    T.contents args T.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base (samplingProjectionTest g s a)) bit := by
  intro width T args
  let zero : Fin (sampleFactorBound n d + 1) := ⟨0, Nat.succ_pos _⟩
  have hCount : base ^ (b + 1) ≤ 2 ^ q := (Nat.le_succ _).trans capacity.grid
  have hParam := chartMomentParameter_prefix hRead
  cases a with
  | parameterCoeff k =>
    obtain ⟨hp, _, _, _⟩ := samplingOriginalGramInputs_fits g s hGB capacity none
    have h := originalChartCoefficient_prefix capacity.radix hCount g s (.inl zero) hp
      input (hRead (.inl zero)) k.val bit
    have hOff : samplingThomTargetAddress q (.inl zero : SamplingRootTest m n d) 0 =
        chartMomentParameterOffset q m := by
      change (m + 3) * Wd q + (0 * Wd q + 0) = (m + 3) * Wd q
      rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero]
    let V := originalChartCoefficient S q base b (chartMomentParameterOffset q m) k.val
    change V.contents input V.depth bit.val = polynomialPrefixBits
      (radixWordPolynomial base ((sampleParameterPolynomial g s).coeff k.val)) bit
    dsimp only at h
    rw [hOff] at h
    exact h
  | testCoeff z k =>
    obtain ⟨_, hz, _, _⟩ := samplingOriginalGramInputs_fits g s hGB capacity z
    have h := originalChartCoefficient_prefix capacity.radix hCount g s (.inr z) hz
      input (hRead (.inr z)) k.val bit
    let V := originalChartCoefficient S q base b (originalChartTestOffset q ((samplingTargetOrdinal
      m).index z).val) k.val
    change V.contents input V.depth bit.val = polynomialPrefixBits
      (radixWordPolynomial base ((samplingTestPolynomial g s z).coeff k.val)) bit
    exact h
  | gramCoeff z i j k =>
    obtain ⟨hp, hz, _, _⟩ := samplingOriginalGramInputs_fits g s hGB capacity z
    obtain ⟨hi, hj, hFit, hSize, hk⟩ := capacity.address_fits i j k
    obtain ⟨hEntries, hDet, hSamples⟩ :=
      samplingOriginalGramPencil_fits g s hd hn hm hD hGd hGB hGW capacity z i j
    have hTarget (u : Fin (Wd q)) :
        S.contents input S.depth (originalChartTestOffset q ((samplingTargetOrdinal m).index
          z).val + u.val) =
          polynomialPrefixBits (samplingChartWordHom q b base (samplingTestPolynomial g s z)) u :=
      hRead (.inr z) u
    obtain ⟨hP, hZ⟩ := chartSturmInputRows_reads
      (count := 2 ^ samplingTarskiAddressExponent n d) capacity.radix hCount
      (sampleParameterPolynomial g s) (samplingTestPolynomial g s z) hp hz input hParam hTarget
    let A := chartSturmInputRows S q base b (2 ^ samplingTarskiAddressExponent n d)
      (chartMomentParameterOffset q m) (originalChartTestOffset q ((samplingTargetOrdinal
        m).index z).val)
    have h := originalGramProjection_prefix (S := A) input hP hZ hi hj capacity.word hFit hSize
      capacity.radix
      capacity.grid hk bit hEntries hDet hSamples capacity.division hDegree
    let V := originalGramProjection A q b base (2 ^ samplingTarskiAddressExponent n d) i.val
      j.val k.val width
    change V.contents input V.depth bit.val = _
    exact h

end RelativizedClasses
