import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.CapacityRead

/-! # Stationarity, chart interpolation and sparse moment readout -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Flat (n : ℕ) := MvPolynomial (Fin n) ℤ

/-- From the padded feasibility rows and retained atoms, the stationarity
and chart circuits supply the exact packet for the Thom tests and moments. -/
theorem augmentedChartPacket_after_stationarity {source : LayerSchedule} {q n b m d w base
    t L B W : ℕ}
    (e : Fin w ≃ Fin n ⊕ Fin b) (g : Fin m → Flat w) (s : SamplingShape m n d)
    (hd : 1 < d) (hGd : ∀ i, (g i).totalDegree ≤ d - 1)
    (hGbase : ∀ i, (g i).totalDegree ≤ B)
    (hGw : ∀ i, (intMagnitudeMeasure.mvCoefficients (Fin w)).weight (g i) ≤ 2 ^ W)
    (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hD : WithinExponent L d)
    (degrees : SamplingChartDegreeBounds n d B base) (word : SamplingChartWordBounds n b m
      d t L W base q)
    (input : Fin source.literalCount → Bool) (sideBase : ℕ)
    (hRows : ∀ (row : Fin (n + 2)) (bit : Fin (stationarityGradientPrefix q)),
      source.contents input source.depth (row.val * stationarityGradientPrefix q + bit.val) =
        polynomialPrefixBits (radixWordPolynomial base
          (samplingStationarityRows (fun i => splitBlockPolynomial e (g i)) s row)) bit)
    (hAtoms : SamplingLiftCoefficientReader q (fun j => source.contents input source.depth
      (sideBase + j))
      (fun j => radixPolynomial base (flattenFiber n b (splitBlockPolynomial e (g j))))) :
    let G := fun i => splitBlockPolynomial e (g i)
    let P := projectedChartPrefix q
    let rowBits := samplingStationarityRowBits n t L W
    let count := base ^ (n + 1 + b + 1)
    let stationarityWidth := integerGridDeterminantWidth count (samplingStationaritySampleBits n
      b d rowBits base)
    let S := stationarityScheduleRetaining source q (n + 1) (n + 1) 1 base count stationarityWidth
      sideBase (m * P)
      (stationaritySlotActive s.rows)
    let sampleBits := samplingOuterSampleBits n b d rowBits base
    let width := samplingChartHasseWidth n d base (samplingChartCoefficientBits t L W)
    let T := augmentedChartPacket S q n b m d base sampleBits s.outerOrder.val s.innerOrder.val
      s.liftOrder.val s.direction.val s.chartOrder.val width P
    ChartMomentPacketReads q base (T.contents input T.depth) G s := by
  intro G P rowBits count stationarityWidth S sampleBits width T
  have hRead : ∀ bit : Fin P, S.contents input S.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base (flattenStationarity (n + 1) b
        (samplingPaddedStationarity G s))) bit :=
    stationarityRetaining_sample_prefix e g s hd hGd hGw hn hm degrees word input sideBase
      (m * P) hRows
  have hSaved : SamplingLiftCoefficientReader q (fun j => S.contents input S.depth (P + j))
      (fun j => radixPolynomial base (flattenFiber n b (G j))) := by
    intro a j i
    let addr : Fin (m * P) := ⟨a.val * P + (polynomialPrefixAddress j i).val,
      block_address_lt a (polynomialPrefixAddress j i)⟩
    exact (stationarityScheduleRetaining_saved source q (n + 1) (n + 1) 1 base count
      stationarityWidth
      sideBase (m * P) (stationaritySlotActive s.rows) input addr).trans (hAtoms a j i)
  exact augmentedChartPacket_reads_of_bounds e g s hd hGd hGbase hGw hn hm hD degrees word S
    input hRead hSaved

end RelativizedClasses
