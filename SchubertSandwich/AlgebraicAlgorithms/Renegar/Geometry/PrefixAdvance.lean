import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.PrefixRead
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.StageRead
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.PrefixAdvanceTruth

/-! # The two physical projections advance the same mathematical prefix -/

namespace RelativizedClasses

open PolynomialSystems

/-- Advance the coefficients and truth predicate while preserving the formula's meaning. -/
theorem RenegarPrefixRead.advance {formula : RealQEFormula} {degree width limit stage : ℕ}
    {A previous : LayerSchedule} (within : stage ≤ limit)
    (active : stage < (formula.shape degree width).blocks.length) :
    let shape := formula.shape degree width
    let blocks := renegarRemainingBlocks shape (stage + 1)
    let block := renegarBlockFromRight shape stage active
    let q := renegarSturmWordExponent limit shape
    let base := renegarSturmRadix limit shape
    let p := renegarAugmentedParameters limit shape stage
    ∀ (S : BlockState (blocks ++ [block]))
      (h : RenegarPrefixRead formula degree width q base A previous p S)
      (workspace clock chartWorkspace chartClock truthWorkspace truthClock : ℕ),
      let Q := p.projectAugmented S h.describes
      let n := block.2
      let d := p.evenDegree
      let kept := renegarImportRetained shape
      let rows := samplingTruthFoldRowCount S.tests n d (recoveryChartSlots n d)
      let F := qeQuantifiedTruthFrame S.tests Q.tests n d kept chartWorkspace chartClock
      let B := renegarProjectionStage A shape limit stage workspace clock
      let T := qeQuantifiedTruthStep previous q S.tests Q.tests n d kept chartWorkspace chartClock
        truthWorkspace truthClock (samplingTruthFoldUniversal block.1)
      previous.literalCount = 1 + 2 * S.tests + kept →
      previous.resultCount = 1 →
      rows ≤ 2 ^ q →
      (∀ i < max 1 Q.tests, let V := renegarProjectionStageWorker A shape limit stage i
        V.width ≤ workspace ∧ V.depth ≤ clock) →
      (∀ i < max 1 (samplingShapeOrdinal S.tests n d).size,
        let V := qeRecoveredChartWorker (bitSource (qeQuantifiedTruthSource Q.tests kept).width)
          S.tests n d 0 i
        V.width ≤ chartWorkspace ∧ V.depth ≤ chartClock) →
      (∀ i < max 1 rows, let V := qeQuantifiedChild previous F S.tests Q.tests n d kept i
        V.width ≤ truthWorkspace ∧ V.depth ≤ truthClock) →
      RenegarPrefixRead formula degree width q base B T (renegarAugmentedParameters limit shape
        (stage + 1)) Q := by
  intro shape blocks block q base p S h workspace clock chartWorkspace chartClock truthWorkspace
    truthClock
    Q n d kept rows F B T hLiteral hResult hRows hPoly hChart hChild
  let args (i : Fin A.literalCount) := ((formula.inputWord degree width)[i.val]?).getD false
  obtain ⟨hRead, hKeep⟩ := renegarProjectionStage_reads (limit := limit) (stage := stage)

    (workspace := workspace) (clock := clock)
    shape within active S h.describes A args h.coefficients
    (fun i hi => (hPoly i hi).1) (fun i hi => (hPoly i hi).2)
  have hSign := renegarPrefixAdvanceTruth (q := q) (kept := kept)
    (chartWorkspace := chartWorkspace) (chartClock := chartClock)
    (truthWorkspace := truthWorkspace) (truthClock := truthClock)
    p S h.describes previous (renegarRetainedBits formula degree width)
    hLiteral hResult h.signs hRows hChart hChild
  exact ⟨renegarProject_describes_augmented limit stage shape active within S h.describes,
    hRead, fun i => (hKeep i).trans (h.retained i), hSign,
    fun x => (p.projectAugmented_holds S h.describes x).trans (h.meaning x)⟩

end RelativizedClasses
