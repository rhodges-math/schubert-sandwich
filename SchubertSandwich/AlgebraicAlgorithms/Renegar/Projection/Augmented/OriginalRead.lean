import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.OriginalBank
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.ChartWorkerRead
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.RunRead
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.ReadLocalChoice

/-! # Original projection columns agree with the symbolic block expression -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Flat (b : ℕ) := MvPolynomial (Fin b) ℤ
private abbrev Wd (q : ℕ) := 2 ^ q * 2 ^ q

private theorem castLiteralChain {a b c : ℕ} (input : Fin c → Bool) (h : a = b) (h' : b = c) :
    (fun i : Fin a => input (i.cast (h.trans h'))) =
      fun i => input ((i.cast h).cast h') := by
  funext i
  exact congrArg input (Fin.ext rfl)

/-- The numerical ordinal selects the matching chart, target and polynomial coefficient. -/
theorem originalProjectionWorker_prefix {source : LayerSchedule} {q n b m d w base t L B W : ℕ}
    (e : Fin w ≃ Fin n ⊕ Fin b) (g : Fin m → Flat w) (s : SamplingShape m n d)
    (hd : 1 < d) (hGd : ∀ i, (g i).totalDegree ≤ d - 1)
    (hGbase : ∀ i, (g i).totalDegree ≤ B)
    (hGw : ∀ i, (intMagnitudeMeasure.mvCoefficients (Fin w)).weight (g i) ≤ 2 ^ W)
    (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hD : WithinExponent L d)
    (degrees : SamplingChartDegreeBounds n d B base) (word : SamplingChartWordBounds n b m
      d t L W base q)
    (gram : SamplingOriginalGramCapacity n b d t L B W base q)
    (input : Fin source.literalCount → Bool)
    (hRead : SamplingLiftCoefficientReader q (source.contents input source.depth)
      (fun i => radixPolynomial base (samplingFiberPolynomial e g i)))
    (a : SamplingProjectionAddress m n d)
    (hDegree : (samplingProjectionTest (fun i => splitBlockPolynomial e (g i)) s a).totalDegree
      < base)
    (bit : Fin (Wd q)) :
    let j := ((samplingProjectionOrdinal m n d).index (s, a)).val
    let T := originalProjectionWorker source q n b m d base t L W j
    T.contents (fun i => source.contents input 0 i.val) T.depth bit.val =
      polynomialPrefixBits
        (radixWordPolynomial base (samplingProjectionTest (fun i => splitBlockPolynomial e
          (g i)) s a)) bit := by
  intro j T
  let chart := ((samplingShapeOrdinal m n d).index s).val
  let U := augmentedChartRun source q n b m d base t L W chart
  let G := fun i => splitBlockPolynomial e (g i)
  let D := mvTotalDegreeMeasure (Fin b) ℤ
  let M := intMagnitudeMeasure.mvCoefficients (Fin b)
  have hGD (i : Fin m) : (G i).totalDegree ≤ d - 1 :=
    (splitBlockPolynomial_totalDegree_le e _).trans (hGd i)
  have hGB (i : Fin m) : D.mvCoeffDegree (G i) ≤ B :=
    (splitBlockPolynomial_baseDegree_le e _).trans (hGbase i)
  have hGW (i : Fin m) : (M.mvCoefficients (Fin n)).weight (G i) ≤ 2 ^ W :=
    (intMagnitudeMeasure.splitBlockPolynomial_weight_le e _).trans (hGw i)
  let hU := augmentedChartRun_literalCount source q n b m d base t L W chart
  let args : Fin U.literalCount → Bool := fun i => input (i.cast hU)
  obtain ⟨hTests, _⟩ := augmentedChartRun_reads (source := source)
    e g s hd hGd hGbase hGw hn hm hD degrees word input hRead
  have h := originalChartWorker_prefix (S := U) G s hd hn hm hD hGD hGB hGW gram args hTests
    a hDegree bit
  let count := 2 ^ samplingTarskiAddressExponent n d
  let width := integerGridDeterminantWidth (base ^ (b + 1))
    (samplingOriginalGramSampleBits n b d t L W base)
  let A := originalChartWorker U q b m base count width a.fields
  let hT := originalProjectionWorker_literalCount source q n b m d base t L W j
  let hA := originalChartWorker_literalCount U q b m base count width a.fields
  have hChoice : T = A := originalProjectionWorker_at source s a
  have hAt := LayerSchedule.withInputCount_contents_congr T A hChoice source.literalCount hT
    (hA.trans hU) input bit.val
  simp only [LayerSchedule.withInputCount_contents] at hAt
  have hLiterals : (fun i : Fin T.literalCount => source.contents input 0 i.val) =
      fun i => input (i.cast hT) := by
    funext i
    have hi : i.val < source.literalCount := (i.cast hT).isLt
    rw [LayerSchedule.contents, dite_eq_left hi]
    exact congrArg input (Fin.ext rfl)
  rw [hLiterals]
  refine hAt.trans ?_
  have hArgs := castLiteralChain input hA hU
  rw [hArgs]
  exact h

end RelativizedClasses
