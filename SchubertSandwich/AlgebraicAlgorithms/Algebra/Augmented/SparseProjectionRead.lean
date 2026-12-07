import SchubertSandwich.AlgebraicAlgorithms.Algebra.Augmented.SparseProjectionWorker
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.ChartColumn.Read
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.RunRead

/-! # The sparse projection circuit agrees with the mathematical projection family -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Flat (b : ℕ) := MvPolynomial (Fin b) ℤ

private theorem sparseProjectionWorker_choice (source : LayerSchedule) (q n b m d base t L W : ℕ)
    (j : Fin (sparseProjectionOrdinal m n d).size) :
    let O := sparseProjectionOrdinal m n d
    let addr := O.index.symm j
    let chart := ((samplingShapeOrdinal m n d).index addr.1).val
    let U := augmentedChartRun source q n b m d base t L W chart
    let cap := 2 ^ samplingTarskiAddressExponent n d
    let width := integerGridDeterminantWidth (base ^ b) (sturmColumnSampleBits b cap
      (samplingSturmInputWeight t L W) base)
    let siteAddress := ((sturmProjectionSiteOrdinal cap).index addr.2.2).val
    sparseProjectionWorker source q n b m d base t L W j.val =
      augmentedSturmChartColumn U q m n b d base cap width addr.2.1.val siteAddress := by
  intro O addr chart U cap width siteAddress
  let s := addr.1
  let query := addr.2.1
  let site := addr.2.2
  have ha : (O.index (s, query, site)).val = j.val := congrArg Fin.val (O.index.apply_symm_apply j)
  have hFields := sparseProjectionFields_at s query site
  change sparseProjectionFields m n d (O.index (s, query, site)).val = _ at hFields
  rw [ha] at hFields
  dsimp only [sparseProjectionWorker]
  rw [hFields]

private theorem sparseProjectionWorker_readChoice {source U T A : LayerSchedule}
    (hChoice : T = A) (hU : U.literalCount = source.literalCount)
    (input : Fin source.literalCount → Bool) (wire : ℕ) (value : Bool)
    (h : A.contents (fun i => U.contents (fun j => input (j.cast hU)) 0 i.val) A.depth wire
      = value) :
    T.contents (fun i => source.contents input 0 i.val) T.depth wire = value := by
  subst T
  have hLiteral := LayerSchedule.literalContents_cast (S := source) (T := U) hU input
  rw [hLiteral] at h
  exact h

/-- The packed sparse column has the coefficient addressed by the projection ordinal. -/
theorem sparseProjectionWorker_prefix {source : LayerSchedule} {q n b m d w base t L B W a : ℕ}
    (e : Fin w ≃ Fin n ⊕ Fin b) (g : Fin m → Flat w)
    (hd : 1 < d) (hGd : ∀ i, (g i).totalDegree ≤ d - 1)
    (hGbase : ∀ i, (g i).totalDegree ≤ B)
    (hGw : ∀ i, (intMagnitudeMeasure.mvCoefficients (Fin w)).weight (g i) ≤ 2 ^ W)
    (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hD : WithinExponent L d)
    (degrees : SamplingChartDegreeBounds n d B base) (word : SamplingChartWordBounds n b m
      d t L W base q)
    (hFlat : 2 ^ samplingTarskiAddressExponent n d + samplingSturmInputDegree n d B < base)
    (capacity : SturmColumnPrecisionBounds q base b (2 ^ samplingTarskiAddressExponent n d)
      (samplingSturmInputDegree n d B) (samplingSturmInputWeight t L W) a)
    (input : Fin source.literalCount → Bool)
    (hRead : SamplingLiftCoefficientReader q (source.contents input source.depth)
      (fun i => radixPolynomial base (samplingFiberPolynomial e g i)))
    (j : Fin (sparseProjectionOrdinal m n d).size) (bit : Fin (2 ^ q * 2 ^ q)) :
    let T := sparseProjectionWorker source q n b m d base t L W j.val
    T.contents (fun i => source.contents input 0 i.val) T.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base (projectedSturmFamily e g d j)) bit := by
  intro T
  let O := sparseProjectionOrdinal m n d
  let addr := O.index.symm j
  let s := addr.1
  let query := addr.2.1
  let site := addr.2.2
  let G := fun i => splitBlockPolynomial e (g i)
  let D := mvTotalDegreeMeasure (Fin b) ℤ
  let M := intMagnitudeMeasure.mvCoefficients (Fin b)
  have hGD (i : Fin m) : (G i).totalDegree ≤ d - 1 :=
    (splitBlockPolynomial_totalDegree_le e _).trans (hGd i)
  have hGB (i : Fin m) : D.mvCoeffDegree (G i) ≤ B :=
    (splitBlockPolynomial_baseDegree_le e _).trans (hGbase i)
  have hGW (i : Fin m) : (M.mvCoefficients (Fin n)).weight (G i) ≤ 2 ^ W :=
    (intMagnitudeMeasure.splitBlockPolynomial_weight_le e _).trans (hGw i)
  let chart := ((samplingShapeOrdinal m n d).index s).val
  let U := augmentedChartRun source q n b m d base t L W chart
  let hU := augmentedChartRun_literalCount source q n b m d base t L W chart
  let args : Fin U.literalCount → Bool := fun i => input (i.cast hU)
  obtain ⟨hThom, hSparse⟩ := augmentedChartRun_reads e g s hd hGd hGbase hGw hn hm hD degrees
    word input hRead
  have h := augmentedSturmChartColumn_prefix (S := U) G s hd hn hm hD hGD hGB hGW hFlat capacity
    args hThom query (hSparse query) site bit
  have hChoice := sparseProjectionWorker_choice source q n b m d base t L W j
  dsimp only at hChoice
  have hFinal := sparseProjectionWorker_readChoice hChoice hU input bit.val _ h
  dsimp only [T]
  exact hFinal

end RelativizedClasses
