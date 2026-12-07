import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.StationaryRead
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.Packet

/-! # Exact chart and sparse moment readout at the common precision -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Flat (n : ℕ) := MvPolynomial (Fin n) ℤ

/-- For the exact split sampling input, the chart circuit needs only the
retained stationarity and atom readouts at the common precision. -/
theorem augmentedChartPacket_reads_of_bounds {q n b m d w base sideBase t L B W : ℕ}
    (e : Fin w ≃ Fin n ⊕ Fin b) (g : Fin m → Flat w) (s : SamplingShape m n d)
    (hd : 1 < d) (hGd : ∀ i, (g i).totalDegree ≤ d - 1)
    (hGbase : ∀ i, (g i).totalDegree ≤ B)
    (hGw : ∀ i, (intMagnitudeMeasure.mvCoefficients (Fin w)).weight (g i) ≤ 2 ^ W)
    (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hD : WithinExponent L d)
    (degrees : SamplingChartDegreeBounds n d B base) (word : SamplingChartWordBounds n b m
      d t L W base q)
    (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (hRead : ∀ bit : Fin (projectedChartPrefix q), S.contents input S.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base (flattenStationarity (n + 1) b
        (samplingPaddedStationarity (fun i => splitBlockPolynomial e (g i)) s))) bit)
    (hAtoms : SamplingLiftCoefficientReader q (fun j => S.contents input S.depth (sideBase + j))
      (fun j => radixPolynomial base (flattenFiber n b (splitBlockPolynomial e (g j))))) :
    let G := fun i => splitBlockPolynomial e (g i)
    let rowBits := samplingStationarityRowBits n t L W
    let sampleBits := samplingOuterSampleBits n b d rowBits base
    let width := samplingChartHasseWidth n d base (samplingChartCoefficientBits t L W)
    let T := augmentedChartPacket S q n b m d base sampleBits s.outerOrder.val s.innerOrder.val
      s.liftOrder.val s.direction.val s.chartOrder.val width sideBase
    ChartMomentPacketReads q base (T.contents input T.depth) G s := by
  intro G rowBits sampleBits width T
  let P := samplingPaddedStationarity G s
  let D := mvTotalDegreeMeasure (Fin b) ℤ
  let M := intMagnitudeMeasure.mvCoefficients (Fin b)
  let coeffBits := samplingChartCoefficientBits t L W
  have hGD (i : Fin m) : (G i).totalDegree ≤ d - 1 := (splitBlockPolynomial_totalDegree_le e
    _).trans (hGd i)
  have hGB (i : Fin m) : D.mvCoeffDegree (G i) ≤ B := (splitBlockPolynomial_baseDegree_le e
    _).trans (hGbase i)
  have hGW (i : Fin m) : (M.mvCoefficients (Fin n)).weight (G i) ≤ 2 ^ W :=
    (intMagnitudeMeasure.splitBlockPolynomial_weight_le e _).trans (hGw i)
  obtain ⟨hRowDegree, hRowWeight⟩ := samplingStationarityRows_bounds e g s hd hGd hGw
  obtain ⟨hFlat, hHeight⟩ := samplingFlatStationarity_bounds (bits := rowBits) G s hRowDegree
    (fun i => (samplingLineBits_le hn hm).narrow (hRowWeight i))
  have hP := samplingPaddedStationarity_degree_le G s hd hGD
  have hSpace : WithinExponent (samplingFlatStationarityBits n d rowBits) (n + 1) := by
    apply (WithinExponent.self (n + 1)).mono
    exact ((Nat.le_add_right (n + 1) rowBits).trans (Nat.le_add_right _ _)).trans
      ((le_max_right _ _).trans (Nat.le_succ _))
  have hFit : OuterPencilResultantBounds base (samplingGradientDegree n d) sampleBits P :=
    OuterPencilResultantBounds.ofFlatBounds P degrees.radix degrees.truncation
      (samplingGradientDegree_le_flat n d) hSpace hFlat hHeight degrees.determinant
  have hProjected (i : Option (Fin n)) := samplingProjectedChartInputs_bounds G s hd hn hm hD
    hGD hGB hGW base i
  have hOrder : s.chartOrder.val + 1 ≤ sampleFactorBound n d + 1 := Nat.add_le_add_right
    s.chartOrder.isLt.le _
  have h := augmentedChartPacket_reads (coefficientWidth := coeffBits) (sampleBits := sampleBits)
    (width := width)
    word.wordExponent degrees.radix word.outerDimension degrees.truncation word.outerGrid G s
    ((Nat.le_of_lt_succ s.outerOrder.isLt).trans_lt degrees.outerOrder)
    ((Nat.le_of_lt_succ s.innerOrder.isLt).trans_lt degrees.innerOrder)
    ((Nat.le_of_lt_succ s.liftOrder.isLt).trans_lt degrees.liftOrder)
    (hFlat.trans_lt degrees.stationarity) (hP.trans_lt degrees.perturbation) degrees.perturbation
      hFit S input hRead hAtoms
    (fun k => word.momentPower k.val) ((sampleResultantCoefficient_degree_le G s).trans_lt
      degrees.liftOrder)
    (fun i => (hProjected i).1.trans_lt degrees.chart) (fun i => (hProjected i).2)
    (hOrder.trans_lt word.chartOrder) (hasseOperandBound_mono_order base coeffBits hOrder)
    word.chartDivision word.outerDivision
  exact h

/-- The same resource estimates also supply the chart tests and all sparse moments. -/
theorem chartMomentBank_read_of_bounds {source : LayerSchedule} {q n b m d w t L B W base : ℕ}
    (e : Fin w ≃ Fin n ⊕ Fin b) (g : Fin m → Flat w) (s : SamplingShape m n d)
    (hd : 1 < d) (hGd : ∀ i, (g i).totalDegree ≤ d - 1)
    (hGbase : ∀ i, (g i).totalDegree ≤ B)
    (hGw : ∀ i, (intMagnitudeMeasure.mvCoefficients (Fin w)).weight (g i) ≤ 2 ^ W)
    (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hD : WithinExponent L d)
    (degrees : SamplingChartDegreeBounds n d B base) (word : SamplingChartWordBounds n b m
      d t L W base q)
    (input : Fin source.literalCount → Bool)
    (hReads : ChartMomentPacketReads q base (source.contents input source.depth)
      (fun i => splitBlockPolynomial e (g i)) s) :
    let G := fun i => splitBlockPolynomial e (g i)
    let P := 2 ^ q * 2 ^ q
    let retained := (m + 3) * P + (sampleFactorBound n d + 1) * P
    let T := chartMomentBank source q q b m n d base
    (∀ (test : SamplingRootTest m n d) (bit : Fin P),
      T.contents input T.depth (samplingThomTargetAddress q test bit.val) =
        polynomialPrefixBits (samplingChartWordHom q b base (samplingRootTestPolynomial G s
          test)) bit) ∧
    (∀ (query : Fin (sparseSturmQueryCount (sparseProjectionTestCount m n d) (sampleFactorBound n
      d))) (bit : Fin P),
      T.contents input T.depth (retained + (query.val * P + bit.val)) =
        polynomialPrefixBits (samplingChartWordHom q b base (samplingRootSparsePolynomial G s
          query)) bit) := by
  intro G P retained T
  let D := mvTotalDegreeMeasure (Fin b) ℤ
  let M := intMagnitudeMeasure.mvCoefficients (Fin b)
  have hGD (i : Fin m) : (G i).totalDegree ≤ d - 1 := (splitBlockPolynomial_totalDegree_le e
    _).trans (hGd i)
  have hGB (i : Fin m) : D.mvCoeffDegree (G i) ≤ B := (splitBlockPolynomial_baseDegree_le e
    _).trans (hGbase i)
  have hGW (i : Fin m) : (M.mvCoefficients (Fin n)).weight (G i) ≤ 2 ^ W :=
    (intMagnitudeMeasure.splitBlockPolynomial_weight_le e _).trans (hGw i)
  have hCoeff (i : Fin m) (a : Fin n →₀ ℕ) : ((G i).coeff a).totalDegree < base :=
    ((D.mvCoeff_degree_le _ _).trans (hGB i)).trans_lt degrees.atom
  have hFlat (i : Fin m) : (flattenFiber n b (G i)).totalDegree < base := by
    rw [show flattenFiber n b (G i) = rename (finSumFinEquiv ∘ e) (g i) from
      flattenFiber_splitBlockPolynomial e _]
    exact ((totalDegree_rename_le _ _).trans (hGbase i)).trans_lt degrees.atom
  have hParameter := (samplingProjectedChartInputs_bounds G s hd hn hm hD hGD hGB hGW base none).1
  exact chartMomentBank_read (source := source) (t := q) degrees.radix ((Nat.le_succ d).trans_lt
    degrees.row)
    word.chartSpace word.chartFactors word.chartRows word.chartGrid word.chartWhole
      word.nontrivialWord
    word.chartOrder.le word.sparseSupport input G s hCoeff hFlat (hParameter.trans_lt
      degrees.chart) hReads

end RelativizedClasses
