import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.PrefixSchedule
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.PrefixAdvance
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.Polarity
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Truth.BlockCapacity

/-! # Advance an active prefix at the schedule's shape and register counts -/

namespace RelativizedClasses

open PolynomialSystems

private theorem prefixPredicateLiteralsAtShape {limit stage : ℕ}
    (P : RenegarPrefixSchedule limit stage) (packet : List Bool) (shape : RealQEShape)
    (hShape : qeExpandedShape limit packet = shape) :
    (P.predicate packet).literalCount =
      1 + 2 * (renegarAugmentedParameters limit shape stage).tests + renegarImportRetained
        shape := by
  have h := P.predicateLiterals packet
  change (P.predicate packet).literalCount =
    1 + 2 * (renegarAugmentedParameters limit (qeExpandedShape limit packet) stage).tests +
      renegarImportRetained (qeExpandedShape limit packet) at h
  rw [hShape] at h
  exact h

private theorem polarityFold (quantifier : RealQuantifier) :
    polarityBit quantifier = samplingTruthFoldUniversal quantifier := by
  cases quantifier <;> rfl

/-- At an active stage, the shape-level schedules read the projected state and its truth. -/
theorem RenegarPrefixSchedule.reads_next_active {limit stage : ℕ}
    (P : RenegarPrefixSchedule limit stage) (within : stage ≤ limit)
    (formula : RealQEFormula) (degree width : ℕ) (packet : List Bool)
    (hShape : qeExpandedShape limit packet = formula.shape degree width)
    (active : stage < (formula.shape degree width).blocks.length)
    (S : BlockState (renegarRemainingBlocks (formula.shape degree width) stage))
    (prior : RenegarPrefixRead formula degree width (renegarSturmWordExponent limit (formula.shape
      degree width))
      (renegarSturmRadix limit (formula.shape degree width)) (P.coefficients packet)
        (P.predicate packet)
      (renegarAugmentedParameters limit (formula.shape degree width) stage) S)
    (workspace clock cw ct tw tt : ℕ) :
    let s := formula.shape degree width
    let p := renegarAugmentedParameters limit s stage
    let next := renegarAugmentedParameters limit s (stage + 1)
    let q := renegarSturmWordExponent limit s
    let n := renegarBlockWidthFromRight s stage
    let d := p.evenDegree
    let kept := renegarImportRetained s
    let F := qeQuantifiedTruthFrame p.tests next.tests n d kept cw ct
    let A := renegarProjectionStage (P.coefficients packet) s limit stage workspace clock
    let T := qeQuantifiedTruthStep (P.predicate packet) q p.tests next.tests n d kept cw ct tw tt
      (renegarUniversalFromRight s stage)
    (∀ i < max 1 next.tests,
      let V := renegarProjectionStageWorker (P.coefficients packet) s limit stage i
      V.width ≤ workspace ∧ V.depth ≤ clock) →
    (∀ i < max 1 (samplingShapeOrdinal p.tests n d).size,
      let V := qeRecoveredChartWorker (bitSource (qeQuantifiedTruthSource next.tests kept).width)
        p.tests n d 0 i
      V.width ≤ cw ∧ V.depth ≤ ct) →
    (∀ i < max 1 (samplingTruthFoldRowCount p.tests n d (recoveryChartSlots n d)),
      let V := qeQuantifiedChild (P.predicate packet) F p.tests next.tests n d kept i
      V.width ≤ tw ∧ V.depth ≤ tt) →
    ∃ Q : BlockState (renegarRemainingBlocks s (stage + 1)),
      RenegarPrefixRead formula degree width q (renegarSturmRadix limit s) A T next Q := by
  intro s p next q n d kept F A T hProject hChart hChild
  let tail := renegarRemainingBlocks s (stage + 1)
  let block := renegarBlockFromRight s stage active
  let e : renegarRemainingBlocks s stage = tail ++ [block] := renegarRemainingBlocks_snoc s active
  let U : BlockState (tail ++ [block]) := e ▸ S
  have hU := prior.cast e
  let Q := p.projectAugmented U hU.describes
  have hm : p.tests = U.tests := hU.describes.tests_eq
  have hn : n = block.2 := renegarBlockWidthFromRight_eq s active
  have hNext : next.tests = Q.tests :=
    (renegarProject_describes_augmented limit stage s active within U hU.describes).tests_eq
  have hPol : renegarUniversalFromRight s stage = samplingTruthFoldUniversal block.1 :=
    (renegarUniversalFromRight_eq s active).trans (polarityFold block.1)
  have hLiteral : (P.predicate packet).literalCount = 1 + 2 * U.tests + kept := by
    have h := prefixPredicateLiteralsAtShape P packet s hShape
    change (P.predicate packet).literalCount = 1 + 2 * p.tests + kept at h
    rw [hm] at h
    exact h
  have hRows := renegarAugmentedStage_truthRowCount_le limit stage s within active
  change samplingTruthFoldRowCount p.tests n d (recoveryChartSlots n d) ≤ 2 ^ q at hRows
  rw [hm, hn] at hRows
  let G := qeQuantifiedTruthFrame U.tests Q.tests block.2 d kept cw ct
  have hF : F = G := by
    change qeQuantifiedTruthFrame p.tests next.tests n d kept cw ct = G
    rw [hm, hNext, hn]
  have hWork (i : ℕ) (hi : i < max 1 Q.tests) :
      let V := renegarProjectionStageWorker (P.coefficients packet) s limit stage i
      V.width ≤ workspace ∧ V.depth ≤ clock :=
    hProject i (hNext.symm ▸ hi)
  have hCharts (i : ℕ) (hi : i < max 1 (samplingShapeOrdinal U.tests block.2 d).size) :
      let V := qeRecoveredChartWorker (bitSource (qeQuantifiedTruthSource Q.tests kept).width)
        U.tests block.2 d 0 i
      V.width ≤ cw ∧ V.depth ≤ ct := by
    have hi' : i < max 1 (samplingShapeOrdinal p.tests n d).size := by
      rw [hm, hn]
      exact hi
    have h := hChart i hi'
    dsimp only at h
    rw [hm, hNext, hn] at h
    exact h
  have hChildren (i : ℕ)
      (hi : i < max 1 (samplingTruthFoldRowCount U.tests block.2 d (recoveryChartSlots
        block.2 d))) :
      let V := qeQuantifiedChild (P.predicate packet) G U.tests Q.tests block.2 d kept i
      V.width ≤ tw ∧ V.depth ≤ tt := by
    have hi' : i < max 1 (samplingTruthFoldRowCount p.tests n d (recoveryChartSlots n d)) := by
      rw [hm, hn]
      exact hi
    have h := hChild i hi'
    dsimp only at h
    rw [hF, hm] at h
    exact h
  have read := RenegarPrefixRead.advance (formula := formula) (degree := degree) (width := width)
    (limit := limit) (stage := stage) within active U hU workspace clock cw ct tw tt
    hLiteral (P.predicateResult packet) hRows hWork hCharts hChildren
  refine ⟨Q, ?_⟩
  have hT : T = qeQuantifiedTruthStep (P.predicate packet) q U.tests Q.tests block.2 d kept
    cw ct tw tt
      (samplingTruthFoldUniversal block.1) := by
    change qeQuantifiedTruthStep (P.predicate packet) q p.tests next.tests n d kept cw ct tw tt
      (renegarUniversalFromRight s stage) = _
    rw [hm, hNext, hn, hPol]
  rw [hT]
  exact read

end RelativizedClasses
