import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.CapacityWords
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Schedule.Retaining

/-! # Exact retained stationarity prefix using the common chart precision -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

/-- The stationarity circuit's matrix, degree and exact division hypotheses
follow from the split atom bounds and the common chart word. -/
theorem stationarityRetaining_sample_prefix {source : LayerSchedule} {n b m d w base q t L B W : ℕ}
    (e : Fin w ≃ Fin n ⊕ Fin b) (g : Fin m → MvPolynomial (Fin w) ℤ) (s : SamplingShape m n d)
    (hd : 1 < d) (hGd : ∀ i, (g i).totalDegree ≤ d - 1)
    (hGw : ∀ i, (intMagnitudeMeasure.mvCoefficients (Fin w)).weight (g i) ≤ 2 ^ W)
    (hn : n + 2 ≤ t) (hm : WithinExponent L m)
    (degrees : SamplingChartDegreeBounds n d B base) (word : SamplingChartWordBounds n b m
      d t L W base q)
    (input : Fin source.literalCount → Bool) (sideBase extra : ℕ)
    (hRead : ∀ (row : Fin (n + 2)) (bit : Fin (stationarityGradientPrefix q)),
      source.contents input source.depth (row.val * stationarityGradientPrefix q + bit.val) =
        polynomialPrefixBits (radixWordPolynomial base
          (samplingStationarityRows (fun i => splitBlockPolynomial e (g i)) s row)) bit)
    (bit : Fin (stationarityGradientPrefix q)) :
    let count := base ^ (n + 1 + b + 1)
    let sampleBits := samplingStationaritySampleBits n b d (samplingStationarityRowBits n t
      L W) base
    let width := integerGridDeterminantWidth count sampleBits
    let T := stationarityScheduleRetaining source q (n + 1) (n + 1) 1 base count width
      sideBase extra
      (stationaritySlotActive s.rows)
    T.contents input T.depth bit.val = polynomialPrefixBits (radixWordPolynomial base
      (flattenStationarity (n + 1) b (samplingPaddedStationarity (fun i => splitBlockPolynomial e
        (g i)) s))) bit := by
  intro count sampleBits width T
  let G := fun i => splitBlockPolynomial e (g i)
  let R := samplingStationarityRows G s
  let active := stationaritySlotActive s.rows
  let hSpatial : 1 + (n + 1) ≤ n + 1 + b + 1 := by omega
  obtain ⟨hD, hW⟩ := samplingStationarityRows_bounds e g s hd hGd hGw
  have hBits (i : Fin (n + 2)) : WithinExponent (samplingStationarityRowBits n t L W)
      ((intMagnitudeMeasure.mvCoefficients (Fin (n + 1 + b + 1))).weight (R i)) :=
    (samplingLineBits_le hn hm).narrow (hW i)
  have hSmall : 2 * (d + 1 - 1) ≤ samplingFlatStationarityDegree n d :=
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hDet : (n + 2) * (2 * (d + 1 - 1)) < base :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))).trans_lt degrees.stationarity
  have hp := stationarityScheduleRetaining_prefix (source := source) (sampleBits := sampleBits)
    word.wordExponent degrees.radix word.stationarityGrid hSpatial word.stationarityShape active
      input sideBase extra R
    (fun i => (hD i).trans_lt degrees.row) hRead bit
    (fun i j => ((stationarityRowsGram_degree_le hSpatial active R hD i j).trans hSmall).trans_lt
      degrees.stationarity)
    ((stationarityRowsGram_det_degree_le hSpatial active R hD).trans_lt hDet)
    (stationarityRowsGram_sample_le degrees.radix hSpatial active R hD hBits hDet)
      word.stationarityDivision
  exact hp.trans (congrArg (fun Q => polynomialPrefixBits (radixWordPolynomial base Q) bit)
    (stationarityRowsPolynomial_matches hSpatial _ _ s.rows))

end RelativizedClasses
