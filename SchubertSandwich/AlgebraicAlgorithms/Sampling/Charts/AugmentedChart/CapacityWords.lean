import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.CapacityDegrees
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.CapacityOuter
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Capacity.Grid
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.MomentProjectionDirectory
import SchubertSandwich.AlgebraicAlgorithms.Algebra.HasseDerivativeBounds
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.Budget

/-! # Common signed-word room for stationarity, resultant and chart arithmetic -/

namespace PolynomialSystems

open RelativizedClasses

/-- Bound the stationarity Gram samples by combining the Gram coefficient height and the squared
radix grid size. -/
abbrev samplingStationaritySampleBits (n b d rowBits base : ℕ) : ℕ :=
  samplingStationarityGramBits n d rowBits + (base ^ (n + 1 + b + 1)) ^ 2

/-- Bound the outer pencil samples using the stationarity degrees, coefficient height and radix. -/
abbrev samplingOuterSampleBits (n b d rowBits base : ℕ) : ℕ :=
  outerPencilSampleBits (n + 1) b (samplingGradientDegree n d)
    (samplingFlatStationarityDegree n d) (samplingFlatStationarityBits n d rowBits) base

/-- Reserve the Hasse operand width for the chart's factor bound, radix and coefficient height. -/
abbrev samplingChartHasseWidth (n d base coefficientBits : ℕ) : ℕ :=
  hasseOperandBound base (sampleFactorBound n d + 1) coefficientBits

/-- Resource margins common to the stationarity, interpolation, Hasse and
sparse moment circuits of every chart at the same shape. -/
structure SamplingChartWordBounds (n b m d t L W base q : ℕ) : Prop where
  wordExponent : 0 < q
  nontrivialWord : 1 < 2 ^ q
  stationarityGrid : base ^ (n + 1 + b + 1) + 1 ≤ 2 ^ q
  stationarityShape : (n + 2) * (n + 2) ≤ 2 ^ q
  stationarityDivision :
    let count := base ^ (n + 1 + b + 1)
    let width := integerGridDeterminantWidth count
      (samplingStationaritySampleBits n b d (samplingStationarityRowBits n t L W) base)
    fixedScaleDivisionCapacity (width + 1) width < 2 ^ q
  outerDimension : base ^ (n + 1) + 1 ≤ 2 ^ q
  outerGrid : base ^ (n + 2 + (b + 2)) + 1 ≤ 2 ^ q
  outerDivision :
    let count := base ^ (n + 2 + (b + 2))
    let width := integerGridDeterminantWidth count
      (samplingOuterSampleBits n b d (samplingStationarityRowBits n t L W) base)
    fixedScaleDivisionCapacity (width + 1) width < 2 ^ q
  momentPower : ∀ index : ℕ, momentProjectionExponent n base index < 2 ^ q
  chartOrder : sampleFactorBound n d + 1 < 2 ^ q
  chartDivision :
    let width := samplingChartHasseWidth n d base (samplingChartCoefficientBits t L W)
    fixedScaleDivisionCapacity (width + 1) width < 2 ^ q
  chartSpace : base ^ n ≤ 2 ^ q
  chartFactors : (n + 1) * (d + 1) + 1 ≤ 2 ^ q
  chartRows : m ≤ 2 ^ q
  chartGrid : base ^ (b + 1) ≤ 2 ^ q
  chartWhole : base ^ (n + b) ≤ 2 ^ q
  sparseSupport : sparseSturmSupport (sampleFactorBound n d) * 2 ≤ 2 ^ q

private theorem samplingLineHeight_withinExponent {n t L : ℕ} (hn : n + 2 ≤ t) :
    WithinExponent (4 * samplingDimensionExponent t L) (samplingLineHeightFactor n t L) := by
  let H := samplingDimensionExponent t L
  have hH : 2 * t + L + 4 ≤ H := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hNat (j : ℕ) (hj : j ≤ H) : WithinExponent H j := (WithinExponent.self H).narrow hj
  have hM := ((hNat t (by omega)).add ((hNat (L + 4) (by omega)).mul (hNat (n + 1)
    (by omega)))).succ
  exact (((hNat 3 (by omega)).add hM).succ).mono (by change _ ≤ 4 * H; omega)

private theorem momentProjectionExponent_le (n base i : ℕ) (hb : 0 < base) :
    momentProjectionExponent n base i ≤ n * (n * base) := by
  unfold momentProjectionExponent
  calc
    _ ≤ ∑ _j : Fin n, n * base := by
      apply Finset.sum_le_sum
      intro j _
      exact Nat.mul_le_mul j.isLt.le (Nat.mod_lt _ hb).le
    _ = _ := by simp

private theorem chartSize_of_within {a s : ℕ} (h : WithinExponent a s) : WithinExponent
    (a + 1) s.size :=
  (WithinExponent.self (a + 1)).narrow (Nat.size_le.mpr
    (h.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))

private theorem hasseWidth_within {a base order coefficientBits : ℕ}
    (hb : WithinExponent a base) (ho : WithinExponent a order) (hw : WithinExponent a
      coefficientBits) :
    WithinExponent (2 * a + 2) (hasseOperandBound base order coefficientBits) := by
  have hFactor := (chartSize_of_within ho).mul ho
  have hDerivative := ((chartSize_of_within hb).mul ho).add hw
  exact max_le (hFactor.mono (by omega)) (hDerivative.mono (by omega))

private theorem hasseDivision_lt {a q width : ℕ}
    (hw : WithinExponent (2 * a + 2) width) (hq : 6 * a + 9 ≤ q) :
    fixedScaleDivisionCapacity (width + 1) width < 2 ^ q := by
  have hThree : WithinExponent 2 3 := by decide
  have hW : WithinExponent (2 * a + 3) (width + 3) := (hw.add hThree).mono (by omega)
  have hCap : fixedScaleDivisionCapacity (width + 1) width ≤ (width + 3) ^ 2 := by
    unfold fixedScaleDivisionCapacity
    nlinarith
  exact (hCap.trans (hW.pow 2)).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

/-- A dimension cap for the outer grid also contains the smaller stationarity,
chart and moment grids. -/
theorem samplingChartWordBounds_of_shape {n b m d t L W V base q a : ℕ}
    (hb : 1 < base) (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hd : WithinExponent L d)
    (hW : WithinExponent V (W + 1))
    (hAddress : V + 512 * (samplingDimensionExponent t L + 1) ≤ a)
    (hGrid : WithinExponent a (base ^ (n + 2 + (b + 2)))) (hq : 6 * a + 9 ≤ q) :
    SamplingChartWordBounds n b m d t L W base q := by
  let H := samplingDimensionExponent t L
  let F := sampleFactorBound n d
  let N := resultantMatrixBound (n + 1) (sampleEquationDegree n d)
  let rowBits := samplingStationarityRowBits n t L W
  let gramEntry := (n + 1) + ((d + 1 + rowBits) + (d + 1 + rowBits)) + 1
  let flatBits := samplingFlatStationarityBits n d rowBits
  let coeffBits := samplingChartCoefficientBits t L W
  let J := samplingFlatStationarityDegree n d
  have hH : 2 * t + L + 4 ≤ H := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
  have hL : L ≤ H := by omega
  change V + 512 * (H + 1) ≤ a at hAddress
  have hSmall : V + 64 * H + 8 ≤ a := by
    have h : 64 * H + 8 ≤ 512 * (H + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (by decide)
    exact ((Nat.add_assoc V (64 * H) 8).le.trans (Nat.add_le_add_left h V)).trans hAddress
  have hHa : 6 * H + 10 ≤ a := by omega
  have hdH : WithinExponent H d := hd.mono hL
  have hSize : WithinExponent H (n + 2) := (WithinExponent.self H).narrow (by omega)
  have hSize' : WithinExponent H (n + 1) := hSize.narrow (Nat.le_succ _)
  have hF : WithinExponent H F := (projectionDimension_exponent hn hd).1
  have hN : WithinExponent H N := (projectionDimension_exponent hn hd).2
  have hTwo : WithinExponent 1 2 := le_rfl
  have hJ : WithinExponent (2 * H + 2) J :=
    (hSize.mul (hTwo.mul hdH.succ)).mono (by omega)
  have hRB : WithinExponent (V + 4 * H) rowBits :=
    hW.mul (samplingLineHeight_withinExponent (L := L) hn)
  have hPair : WithinExponent (V + 4 * H + 1) (d + 1 + rowBits) :=
    (hdH.succ.add hRB).mono (by omega)
  have hEntry : WithinExponent (V + 4 * H + 4) gramEntry :=
    ((hSize'.add (hPair.add hPair)).succ).mono (by omega)
  have hGram : WithinExponent (V + 5 * H + 5) (samplingStationarityGramBits n d rowBits) :=
    ((hSize.mul hSize).add (hEntry.mul hSize)).mono (by omega)
  have hSquares : WithinExponent (V + 4 * H + 2) (n + 1 + rowBits + rowBits) :=
    ((hSize'.add hRB).add hRB).mono (by omega)
  have hFlat0 : WithinExponent (V + 5 * H + 5)
      (max (samplingStationarityGramBits n d rowBits) (n + 1 + rowBits + rowBits)) :=
    max_le hGram (hSquares.mono (by omega))
  have hFlat : WithinExponent (V + 5 * H + 6) flatBits := hFlat0.succ
  have hOuter : WithinExponent (V + 5 * H + 8) (J + flatBits + 2) :=
    ((hJ.add hFlat).add hTwo).mono (by omega)
  have hCoeff : WithinExponent (V + 64 * H) coeffBits :=
    hW.mul (show WithinExponent (64 * H) (2 ^ (64 * H)) from le_rfl)
  have hBasePos : 0 < base := Nat.zero_lt_of_lt hb
  have grid (k : ℕ) (hk : k ≤ n + 2 + (b + 2)) : WithinExponent a (base ^ k) :=
    hGrid.narrow (Nat.pow_le_pow_right hBasePos hk)
  have hbA : WithinExponent a base := by simpa only [pow_one] using grid 1 (by omega)
  have hStatGrid := grid (n + 1 + b + 1) (by omega)
  have hStationarity := sturmTaggedDivisionCapacity_lt
    (hSize.mono (by omega : H ≤ a)) (hEntry.mono (by omega : V + 4 * H + 4 ≤ a)) hStatGrid
  have hResultant := sturmTaggedDivisionCapacity_lt
    (hN.mono (by omega : H ≤ a)) (hOuter.mono (by omega : V + 5 * H + 8 ≤ a)) hGrid
  have hOrderCap : WithinExponent a (F + 1) := hF.succ.mono (by omega)
  have hCoeffCap : WithinExponent a coeffBits := hCoeff.mono ((Nat.le_add_right _ 8).trans hSmall)
  have hWidth : WithinExponent (2 * a + 2) (samplingChartHasseWidth n d base coeffBits) :=
    hasseWidth_within hbA hOrderCap hCoeffCap
  have hChart := hasseDivision_lt hWidth hq
  have hPower : ∀ i, momentProjectionExponent n base i < 2 ^ q := by
    intro i
    have hn' : WithinExponent a n := (hSize.mono (by omega : H ≤ a)).narrow (by omega)
    exact ((hn'.mul (hn'.mul hbA)).narrow (momentProjectionExponent_le n base i hBasePos)).trans_lt
      (Nat.pow_lt_pow_right (by decide) (by omega))
  have hSupport : WithinExponent (H + 2) (sparseSturmSupport F) :=
    ((hTwo.mul (WithinExponent.self (max 1 H))).narrow (sparseSturmSupport_le hF)).mono (by omega)
  have hWord := Nat.pow_le_pow_right (by decide : 0 < 2) hq
  refine ⟨by omega, Nat.one_lt_pow (by omega) (by decide), (sturmArithmeticAddress_lt
    hStatGrid hq).le,
    (hSize.mul hSize).mono (by omega), hStationarity.trans_le hWord,
    (sturmArithmeticAddress_lt (grid (n + 1) (by omega)) hq).le, (sturmArithmeticAddress_lt
      hGrid hq).le,
    hResultant.trans_le hWord, hPower,
    sturmArithmeticAddress_lt (hF.mono (by omega : H ≤ a)) hq, hChart,
    (grid n (by omega)).mono (by omega), (hSize'.mul hdH.succ).succ.mono (by omega),
      hm.mono (by omega),
    (grid (b + 1) (by omega)).mono (by omega), (grid (n + b) (by omega)).mono (by omega),
    (hSupport.mul hTwo).mono (by omega)⟩

end PolynomialSystems
