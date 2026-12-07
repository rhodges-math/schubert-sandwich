import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.Run

/-! # Exact sampling chart readback from a split atom bank -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Flat (b : ℕ) := MvPolynomial (Fin b) ℤ

/-- Exact Thom tests and sparse moments of one chart, in their addressed bank. -/
structure ChartMomentBankReads {m n b d : ℕ} (q base : ℕ) (read : ℕ → Bool)
    (g : Fin m → MvPolynomial (Fin n) (Flat b)) (s : SamplingShape m n d) : Prop where
  tests (test : SamplingRootTest m n d) (bit : Fin (projectedChartPrefix q)) :
    read (samplingThomTargetAddress q test bit.val) =
      polynomialPrefixBits (samplingChartWordHom q b base (samplingRootTestPolynomial g s test)) bit
  sparse (query : Fin (sparseSturmQueryCount (sparseProjectionTestCount m n d)
    (sampleFactorBound n d)))
      (bit : Fin (projectedChartPrefix q)) :
    read ((m + 3) * projectedChartPrefix q + (sampleFactorBound n d + 1) * projectedChartPrefix q +
      (query.val * projectedChartPrefix q + bit.val)) =
        polynomialPrefixBits (samplingChartWordHom q b base (samplingRootSparsePolynomial g
          s query)) bit

/-- The chart packet is preserved from the objective and feasibility rows through interpolation. -/
theorem augmentedChartRun_packet {source : LayerSchedule} {q n b m d w base t L B W : ℕ}
    (e : Fin w ≃ Fin n ⊕ Fin b) (g : Fin m → Flat w) (s : SamplingShape m n d)
    (hd : 1 < d) (hGd : ∀ i, (g i).totalDegree ≤ d - 1)
    (hGbase : ∀ i, (g i).totalDegree ≤ B)
    (hGw : ∀ i, (intMagnitudeMeasure.mvCoefficients (Fin w)).weight (g i) ≤ 2 ^ W)
    (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hD : WithinExponent L d)
    (degrees : SamplingChartDegreeBounds n d B base) (word : SamplingChartWordBounds n b m
      d t L W base q)
    (input : Fin source.literalCount → Bool)
    (hRead : SamplingLiftCoefficientReader q (source.contents input source.depth)
      (fun i => radixPolynomial base (samplingFiberPolynomial e g i))) :
    let chart := ((samplingShapeOrdinal m n d).index s).val
    let f := readSamplingShapeFields n d chart
    let P := projectedChartPrefix q
    let rb := samplingStationarityRowBits n t L W
    let count := base ^ (n + 1 + b + 1)
    let sw := integerGridDeterminantWidth count (samplingStationaritySampleBits n b d rb base)
    let O := augmentedChartCapture source q m n d base chart
    let side := augmentedChartCaptureSide source q m n d base chart
    let A := stationarityScheduleRetaining O q (n + 1) (n + 1) 1 base count sw side (m * P)
      (augmentedChartSlotActive m n d chart)
    let bits := samplingOuterSampleBits n b d rb base
    let width := samplingChartHasseWidth n d base (samplingChartCoefficientBits t L W)
    let T := augmentedChartPacket A q n b m d base bits f.outerOrder f.innerOrder f.liftOrder
      f.direction
      f.chartOrder width P
    ChartMomentPacketReads q base (T.contents input T.depth) (fun i => splitBlockPolynomial e
      (g i)) s := by
  intro chart f P rb count sw O side A bits width T
  obtain ⟨hRows, hAtoms⟩ := augmentedChartCapture_reads e g s hd hGd degrees input hRead
  have h := augmentedChartPacket_after_stationarity (source := O) e g s hd hGd hGbase hGw hn
    hm hD degrees word
    input side hRows hAtoms
  dsimp only [T, f, chart, A]
  rw [readSamplingShapeFields_index, augmentedChartSlotActive_at]
  exact h

/-- Every exact chart derivative and every sparse product is available at its final bit address. -/
theorem augmentedChartRun_reads {source : LayerSchedule} {q n b m d w base t L B W : ℕ}
    (e : Fin w ≃ Fin n ⊕ Fin b) (g : Fin m → Flat w) (s : SamplingShape m n d)
    (hd : 1 < d) (hGd : ∀ i, (g i).totalDegree ≤ d - 1)
    (hGbase : ∀ i, (g i).totalDegree ≤ B)
    (hGw : ∀ i, (intMagnitudeMeasure.mvCoefficients (Fin w)).weight (g i) ≤ 2 ^ W)
    (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hD : WithinExponent L d)
    (degrees : SamplingChartDegreeBounds n d B base) (word : SamplingChartWordBounds n b m
      d t L W base q)
    (input : Fin source.literalCount → Bool)
    (hRead : SamplingLiftCoefficientReader q (source.contents input source.depth)
      (fun i => radixPolynomial base (samplingFiberPolynomial e g i))) :
    let chart := ((samplingShapeOrdinal m n d).index s).val
    let T := augmentedChartRun source q n b m d base t L W chart
    let G := fun i => splitBlockPolynomial e (g i)
    let h := augmentedChartRun_literalCount source q n b m d base t L W chart
    ChartMomentBankReads q base (T.contents (fun i => input (i.cast h)) T.depth) G s := by
  intro chart T G h
  let U := augmentedChartRunPacketSchedule source q n b m d base t L W chart
  have packet : ChartMomentPacketReads q base (U.contents input U.depth) G s :=
    augmentedChartRun_packet (source := source) e g s hd hGd hGbase hGw hn hm hD degrees
      word input hRead
  obtain ⟨hTests, hSparse⟩ :=
    chartMomentBank_read_of_bounds (source := U) e g s hd hGd hGbase hGw hn hm hD degrees
      word input packet
  change ChartMomentBankReads q base
    ((chartMomentBank U q q b m n d base).contents (fun i => input (i.cast h))
      (chartMomentBank U q q b m n d base).depth) G s
  have hArgs : (fun i : Fin (chartMomentBank U q q b m n d base).literalCount =>
      input (i.cast h)) = fun i => input i := by
    funext i
    rfl
  rw [hArgs]
  exact ⟨hTests, hSparse⟩

end RelativizedClasses
