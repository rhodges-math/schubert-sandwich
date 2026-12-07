import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.AugmentedAgreement
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Truth.QuantifiedStepRead

/-! # Transfer the exact quantified truth circuit to the validated block parameters -/

namespace RelativizedClasses

open PolynomialSystems

/-- The truth circuit reads the augmented projection selected by its block parameters. -/
theorem renegarPrefixAdvanceTruth {blocks : List RealBlock} {block : RealBlock}
    {q kept chartWorkspace chartClock truthWorkspace truthClock : ℕ}
    (p : RenegarBlockParameters) (S : BlockState (blocks ++ [block])) (desc : p.Describes S)
    (previous : LayerSchedule) (metadata : Fin kept → Bool)
    (hLiteral : previous.literalCount = 1 + 2 * S.tests + kept) (hResult : previous.resultCount = 1)
    (hTruth : S.SignTruth (fun signs =>
      previous.contents (fun i => qeTruthInputBit signs metadata i.val) previous.depth 0)) :
    let Q := p.projectAugmented S desc
    let n := block.2
    let d := p.evenDegree
    let rows := samplingTruthFoldRowCount S.tests n d (recoveryChartSlots n d)
    let F := qeQuantifiedTruthFrame S.tests Q.tests n d kept chartWorkspace chartClock
    let T := qeQuantifiedTruthStep previous q S.tests Q.tests n d kept chartWorkspace chartClock
      truthWorkspace truthClock (samplingTruthFoldUniversal block.1)
    rows ≤ 2 ^ q →
    (∀ i < max 1 (samplingShapeOrdinal S.tests n d).size,
      let V := qeRecoveredChartWorker (bitSource (qeQuantifiedTruthSource Q.tests kept).width)
        S.tests n d 0 i
      V.width ≤ chartWorkspace ∧ V.depth ≤ chartClock) →
    (∀ i < max 1 rows, let V := qeQuantifiedChild previous F S.tests Q.tests n d kept i
      V.width ≤ truthWorkspace ∧ V.depth ≤ truthClock) →
    Q.SignTruth (fun signs => T.contents (fun i => qeTruthInputBit signs metadata i.val)
      T.depth 0) := by
  intro Q n d rows F T hRows hChart hChild
  have hDegree (i : Fin S.tests) : (S.polynomial i).totalDegree ≤ d - 1 :=
    (desc.degree_le i).trans p.degree_le_evenDegree_sub_one
  exact qeQuantifiedTruthStep_exact (q := q) (d := d) (kept := kept)
    (chartWorkspace := chartWorkspace) (chartClock := chartClock)
    (truthWorkspace := truthWorkspace) (truthClock := truthClock)
    S p.evenDegree_gt_one p.evenDegree_even hDegree previous metadata hLiteral hResult hTruth
    hRows hChart hChild

end RelativizedClasses
