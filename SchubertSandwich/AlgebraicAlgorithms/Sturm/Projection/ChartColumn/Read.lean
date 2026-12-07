import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.ChartColumn.Core
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.ChartColumn.Bounds
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedPreparedRead
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.DispatchOrdinal

/-! # The composed chart circuit returns the exact symbolic Sturm column -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Wd (q : ℕ) := 2 ^ q * 2 ^ q

/-- Transporting the exact input count preserves every literal register. -/
theorem LayerSchedule.literalContents_cast {S T : LayerSchedule} (h : T.literalCount
    = S.literalCount)
    (input : Fin S.literalCount → Bool) :
    T.contents (fun i => input (i.cast h)) 0 = S.contents input 0 := by
  funext i
  by_cases hi : i < T.literalCount
  · have hs : i < S.literalCount := h ▸ hi
    rw [LayerSchedule.contents, LayerSchedule.contents, dite_eq_left hi, dite_eq_left hs]
    exact congrArg input (Fin.ext rfl)
  · have hs : ¬ i < S.literalCount := h ▸ hi
    rw [LayerSchedule.contents, LayerSchedule.contents, dite_eq_right hi, dite_eq_right hs]

private theorem augmentedSturmChartColumn_at (S : LayerSchedule) (q m n b d base cap width
    query : ℕ)
    (site : SturmProjectionSite cap) :
    let count := sturmColumnPrefixCount cap
    let row := SturmRowPrefixLayout.packed q count 0
    let a := row.shifted (sturmPackedRowWidth q count)
    let R := chartSturmInputRows S q base b count (chartMomentParameterOffset q m)
      (chartMomentSparseOffset q m n d query)
    let U := sturmPreparedRowsStage R q count (base ^ b) width site.1.tags a row
    let address := ((sturmProjectionSiteOrdinal cap).index site).val
    augmentedSturmChartColumn S q m n b d base cap width query address =
      sturmSiteDispatchSchedule U q count (base ^ b) width (SturmSiteFields.ofSite site)
        (sturmPreparedRowLayout q count a row) site.2.2.1.val := by
  intro count row a R U address
  dsimp only [augmentedSturmChartColumn, sturmSiteOrdinalSchedule, address]
  rw [sturmSiteOrdinalTags_at, sturmSiteOrdinalFields_at, sturmSiteOrdinalKind_at]

private theorem chartSturmSparsePreparedRows_reads {S : LayerSchedule} {q m n b d base t L
    B W slack : ℕ}
    (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ)) (s : SamplingShape m n d)
    (hd : 1 < d) (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hD : WithinExponent L d)
    (hGd : ∀ i, (g i).totalDegree ≤ d - 1)
    (hGB : ∀ i, (mvTotalDegreeMeasure (Fin b) ℤ).mvCoeffDegree (g i) ≤ B)
    (hGW : ∀ i, ((intMagnitudeMeasure.mvCoefficients (Fin b)).mvCoefficients (Fin n)).weight
      (g i) ≤ 2 ^ W)
    (hFlat : 2 ^ samplingTarskiAddressExponent n d + samplingSturmInputDegree n d B < base)
    (capacity : SturmColumnPrecisionBounds q base b (2 ^ samplingTarskiAddressExponent n d)
      (samplingSturmInputDegree n d B) (samplingSturmInputWeight t L W) slack)
    (input : Fin S.literalCount → Bool)
    (hThom : ∀ (test : SamplingRootTest m n d) (bit : Fin (Wd q)),
      S.contents input S.depth (samplingThomTargetAddress q test bit.val) =
        polynomialPrefixBits (samplingChartWordHom q b base (samplingRootTestPolynomial g s
          test)) bit)
    (query : Fin (sparseSturmQueryCount (sparseProjectionTestCount m n d) (sampleFactorBound n d)))
    (hSparse : ∀ bit : Fin (Wd q), S.contents input S.depth
        ((m + 3) * Wd q + (sampleFactorBound n d + 1) * Wd q + (query.val * Wd q + bit.val)) =
      polynomialPrefixBits (samplingChartWordHom q b base (samplingRootSparsePolynomial g s
        query)) bit)
    (site : SturmProjectionSite (2 ^ samplingTarskiAddressExponent n d)) (i : Fin 7) :
    let cap := 2 ^ samplingTarskiAddressExponent n d
    let width := integerGridDeterminantWidth (base ^ b) (sturmColumnSampleBits b cap
      (samplingSturmInputWeight t L W) base)
    let count := sturmColumnPrefixCount cap
    let row := SturmRowPrefixLayout.packed q count 0
    let a := row.shifted (sturmPackedRowWidth q count)
    let R := chartSturmInputRows S q base b count (chartMomentParameterOffset q m)
      (chartMomentSparseOffset q m n d query.val)
    let U := sturmPreparedRowsStage R q count (base ^ b) width site.1.tags a row
    (sturmPreparedRowLayout q count a row i).Reads q base count
      (U.contents (fun j => R.contents input 0 j.val) U.depth)
      (sturmSiteSymbolicRows (sampleParameterPolynomial g s) (samplingRootSparsePolynomial
        g s query)
        site.1.tags i) := by
  intro cap width count row a R U
  obtain ⟨hp, hr⟩ := samplingSturmInput_flatten_lt g s query hd hn hm hD hGd hGB hGW hFlat
  obtain ⟨hP, hR⟩ := chartSturmSparseInputRows_reads (count := count) capacity.radix
    capacity.grid_le
    g s query hp hr input hThom hSparse
  let stages := samplingSturmColumnStages g s query site.1 hd hn hm hD hGd hGB hGW
  have positive : 0 < q := by have h := capacity.exponent; omega
  have hNumber : 1 < (2 : ℕ) ^ q := Nat.one_lt_pow positive.ne' (by decide)
  have hReads := sturmPreparedRowsStage_reads (S := R) (t := site.1.tags) input hP hR
    (SturmPreparedBounds.ofColumn capacity stages) hNumber capacity.count_lt i
  dsimp only at hReads
  exact hReads

private theorem chartSturmDispatch_literal_prefix {T U : LayerSchedule} {q vars base cap B
    W slack : ℕ}
    (precision : SturmColumnPrecisionBounds q base vars cap B W slack)
    (p r : Polynomial (MvPolynomial (Fin vars) ℤ)) (site : SturmProjectionSite cap)
    (stages : SturmColumnStages (mvTotalDegreeMeasure (Fin vars) ℤ)
      (intMagnitudeMeasure.mvCoefficients (Fin vars))
      p r site.1 B W)
    (rows : Fin 7 → SturmRowPrefixLayout) (sourcePort rowPort : ℕ → Bool) (hPort : sourcePort
      = rowPort)
    (hChoice : T = sturmSiteDispatchSchedule U q (sturmColumnPrefixCount cap) (base ^ vars)
      (integerGridDeterminantWidth (base ^ vars) (sturmColumnSampleBits vars cap W base))
      (SturmSiteFields.ofSite site) rows site.2.2.1.val)
    (hRows : ∀ i : Fin 7, (rows i).Reads q base (sturmColumnPrefixCount cap)
      (U.contents (fun j => rowPort j.val) U.depth) (sturmSiteSymbolicRows p r site.1.tags i))
    (bit : Fin (Wd q)) :
    T.contents (fun i => sourcePort i.val) T.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base (sturmProjectionColumn p r site)) bit := by
  subst T
  subst sourcePort
  exact sturmSiteDispatchSchedule_prefix (S := U) precision p r site stages rows (fun i =>
    rowPort i.val) hRows bit

/-- All input, tag and coefficient addresses refer to the same chart and sparse query. -/
theorem augmentedSturmChartColumn_prefix {S : LayerSchedule} {q m n b d base t L B W slack : ℕ}
    (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ)) (s : SamplingShape m n d)
    (hd : 1 < d) (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hD : WithinExponent L d)
    (hGd : ∀ i, (g i).totalDegree ≤ d - 1)
    (hGB : ∀ i, (mvTotalDegreeMeasure (Fin b) ℤ).mvCoeffDegree (g i) ≤ B)
    (hGW : ∀ i, ((intMagnitudeMeasure.mvCoefficients (Fin b)).mvCoefficients (Fin n)).weight
      (g i) ≤ 2 ^ W)
    (hFlat : 2 ^ samplingTarskiAddressExponent n d + samplingSturmInputDegree n d B < base)
    (capacity : SturmColumnPrecisionBounds q base b (2 ^ samplingTarskiAddressExponent n d)
      (samplingSturmInputDegree n d B) (samplingSturmInputWeight t L W) slack)
    (input : Fin S.literalCount → Bool)
    (hThom : ∀ (test : SamplingRootTest m n d) (bit : Fin (Wd q)),
      S.contents input S.depth (samplingThomTargetAddress q test bit.val) =
        polynomialPrefixBits (samplingChartWordHom q b base (samplingRootTestPolynomial g s
          test)) bit)
    (query : Fin (sparseSturmQueryCount (sparseProjectionTestCount m n d) (sampleFactorBound n d)))
    (hSparse : ∀ bit : Fin (Wd q), S.contents input S.depth
        ((m + 3) * Wd q + (sampleFactorBound n d + 1) * Wd q + (query.val * Wd q + bit.val)) =
      polynomialPrefixBits (samplingChartWordHom q b base (samplingRootSparsePolynomial g s
        query)) bit)
    (site : SturmProjectionSite (2 ^ samplingTarskiAddressExponent n d)) (bit : Fin (Wd q)) :
    let cap := 2 ^ samplingTarskiAddressExponent n d
    let width := integerGridDeterminantWidth (base ^ b) (sturmColumnSampleBits b cap
      (samplingSturmInputWeight t L W) base)
    let address := ((sturmProjectionSiteOrdinal cap).index site).val
    let T := augmentedSturmChartColumn S q m n b d base cap width query.val address
    T.contents (fun i => S.contents input 0 i.val) T.depth bit.val = polynomialPrefixBits
      (radixWordPolynomial base (sturmProjectionColumn (sampleParameterPolynomial g s)
        (samplingRootSparsePolynomial g s query) site)) bit := by
  intro cap width address T
  let count := sturmColumnPrefixCount cap
  let row := SturmRowPrefixLayout.packed q count 0
  let a := row.shifted (sturmPackedRowWidth q count)
  let p := sampleParameterPolynomial g s
  let r := samplingRootSparsePolynomial g s query
  let R := chartSturmInputRows S q base b count (chartMomentParameterOffset q m)
    (chartMomentSparseOffset q m n d query.val)
  let U := sturmPreparedRowsStage R q count (base ^ b) width site.1.tags a row
  let stages := samplingSturmColumnStages g s query site.1 hd hn hm hD hGd hGB hGW
  have hRows (i : Fin 7) := chartSturmSparsePreparedRows_reads (S := S) g s hd hn hm hD hGd
    hGB hGW hFlat
    capacity input hThom query hSparse site i
  have hChoice := augmentedSturmChartColumn_at S q m n b d base cap width query.val site
  dsimp only at hChoice
  have hCountR : R.literalCount = S.literalCount := rfl
  have hLiteral := LayerSchedule.literalContents_cast (S := S) (T := R) hCountR input
  change R.contents input 0 = S.contents input 0 at hLiteral
  have h := chartSturmDispatch_literal_prefix (U := U) capacity p r site stages
    (sturmPreparedRowLayout q count a row) (S.contents input 0) (R.contents input 0) hLiteral.symm
    hChoice hRows bit
  dsimp only [T, address]
  exact h

end RelativizedClasses
