import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.AugmentedGuardedTarskiBank
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.EndpointAddress.Actual

/-! # Augmented projection signs determine the chart's exact sparse query words -/

namespace PolynomialSystems

open RelativizedClasses MvPolynomial Polynomial

variable {blocks : List RealBlock} {block : RealBlock}

/-- Each live word is the determinant Tarski query for its addressed sparse product. -/
theorem BlockState.augmentedSturmChartWordBank_tarskiRead (S : BlockState (blocks ++ [block]))
    (base : Fin (quantifiedVariableCount blocks + 1) → ℝ)
    {d : ℕ} (hd : 1 < d) (he : Even d)
    (hDegree : ∀ i, (S.polynomial i).totalDegree ≤ d - 1)
    (source : LayerSchedule) (input : Fin source.literalCount → Bool) (rowStart : ℕ)
    (hRead : ∀ bit : Fin (1 + 2 * (S.eliminateLastAugmented d hd he hDegree).tests),
      source.contents input source.depth (rowStart + bit.val) =
        qeRetainedRowBits ((S.eliminateLastAugmented d hd he hDegree).signVector base) bit)
    (s : SamplingShape S.tests block.2 d) {q t : ℕ}
    (hSize : augmentedSturmChartQueryCount S.tests block.2 d ≤ 2 ^ t)
    (query : Fin (augmentedSturmChartQueryCount S.tests block.2 d)) (bit : Fin (2 ^ q)) :
    let G := fun j => splitBlockPolynomial (prefixBlockEquiv blocks block) (S.polynomial j)
    let f := samplingBaseEval base
    let p := sampleParameterPolynomial G s
    let g := samplingRootSparsePolynomial G s query
    let chart := ((samplingShapeOrdinal S.tests block.2 d).index s).val
    let T := augmentedSturmChartWordBank source S.tests block.2 d q t rowStart chart
    T.contents input T.depth (query.val * 2 ^ q + bit.val) =
      modularBit (determinantRealQuery (p.map f) (g.map f) : ZMod (2 ^ (2 ^ q))) bit := by
  intro G f p g chart T
  let e := samplingTarskiAddressExponent block.2 d
  let start := samplingAugmentedSturmStart S.tests block.2 d chart
  let columns := fun j => sturmEndpointAddressColumns e (start j)
  let read := source.contents input source.depth
  let j := query.castLE hSize
  have hLive : j.val < augmentedSturmChartQueryCount S.tests block.2 d := query.isLt
  have hWord := guardedTarskiWordBank_reads f p g source (e := e) rowStart start columns
    input j bit (samplingTarskiTags_fit f G s query)
    (fun site => S.sturmProjectionSignAt_queryStart base hd he hDegree read rowStart hRead
      s query site)
    (S.sturmSelectedEndpointPorts_appended base hd he hDegree read rowStart hRead s query)
  refine (augmentedSturmChartWordBank_read source S.tests block.2 d q t rowStart chart input
    j bit).trans
    ((ite_eq_left hLive).trans (hWord.trans ?_))
  by_cases hp : p.map f = 0
  · simp [hp, determinantRealQuery, modularBit]
  · exact ite_eq_left hp

end PolynomialSystems
