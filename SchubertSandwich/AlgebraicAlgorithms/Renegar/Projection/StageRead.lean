import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Stage
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.StepRead
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.GramCapacityRenegar
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.ChartColumn.Bounds

/-! # Project a validated state at its shape-computed precision -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev Wd (q : ℕ) := 2 ^ q * 2 ^ q

private theorem stageInputContents_congr {T U : LayerSchedule} {n : ℕ}
    (h : T = U) (hT : T.literalCount = n) (hU : U.literalCount = n) (input : Fin n → Bool) :
    T.contents (fun i => input (i.cast hT)) T.depth = U.contents (fun i => input (i.cast hU))
      U.depth := by
  subst U
  rfl

/-- At an active stage the shape-based precision suffices to read the projected coefficients and
retained input bits. -/
theorem renegarProjectionStage_reads (shape : RealQEShape) {limit stage workspace clock : ℕ}
    (within : stage ≤ limit) (active : stage < shape.blocks.length)
    (S : BlockState (renegarRemainingBlocks shape (stage + 1) ++ [renegarBlockFromRight shape
      stage active]))
    (desc : (renegarAugmentedParameters limit shape stage).Describes S)
    (source : LayerSchedule) (input : Fin source.literalCount → Bool)
    (hRead : SamplingLiftCoefficientReader (renegarSturmWordExponent limit shape)
      (source.contents input source.depth) (fun i => radixPolynomial (renegarSturmRadix limit shape)
        (S.polynomial i))) :
    let p := renegarAugmentedParameters limit shape stage
    let Q := p.projectAugmented S desc
    let q := renegarSturmWordExponent limit shape
    let base := renegarSturmRadix limit shape
    let T := renegarProjectionStage source shape limit stage workspace clock
    (∀ i, i < max 1 Q.tests → (renegarProjectionStageWorker source shape limit stage i).width
      ≤ workspace) →
    (∀ i, i < max 1 Q.tests → (renegarProjectionStageWorker source shape limit stage i).depth
      ≤ clock) →
    SamplingLiftCoefficientReader q (T.contents input T.depth) (fun i => radixPolynomial base
      (Q.polynomial i)) ∧
    (∀ i : Fin (renegarImportRetained shape),
      T.contents input T.depth (Q.tests * Wd q + i.val) =
        source.contents input source.depth (S.tests * Wd q + i.val)) := by
  intro p Q q base T hWork hClock
  let b := quantifiedVariableCount (renegarRemainingBlocks shape (stage + 1))
  let n := (renegarBlockFromRight shape stage active).2
  let t := renegarBlockScale shape
  let L := t ^ renegarAugmentedPower stage + 2
  have hVars : b + 1 ≤ t := by
    have h := renegarRemainingVariables_le shape (stage + 1)
    change b ≤ quantifiedVariableCount shape.blocks at h
    unfold t renegarBlockScale RealQEShape.geometrySize
    omega
  obtain ⟨hn, hm, hD, hd, hBound, hDegree, hWeight⟩ :=
    renegarAugmentedStage_chart_input_bounds limit stage shape active S desc
  obtain ⟨degrees, word⟩ := renegarStage_chartCapacity_describes limit stage shape within
    active S desc
  have gram := renegarStage_gramCapacity limit stage shape within active
  have caps := renegarAugmentedStage_chart_shape_bounds limit stage shape within active
  have hFlat : 2 ^ samplingTarskiAddressExponent n p.evenDegree +
      samplingSturmInputDegree n p.evenDegree p.degree < base := by
    obtain ⟨_, _, _, hp, hV, hBase, _, _⟩ := caps
    exact samplingSturmFlatDegree_lt hn hm hD hp hV hBase
  have hPrecision := renegarAugmentedStage_sturm_capacity limit stage shape within hVars
  dsimp only at hPrecision
  rw [renegarBlockWidthFromRight_eq shape active] at hPrecision
  have eqW (i : ℕ) :
      renegarProjectionStageWorker source shape limit stage i =
        augmentedProjectionColumnWorker
          (bitSource (lastBlockCoefficientBank (bitSource source.width) q base b n S.tests).width)
          q n (b + 1) S.tests p.evenDegree base t L p.weight i := by
    unfold renegarProjectionStageWorker
    dsimp only
    rw [renegarBlockWidthFromRight_eq shape active, desc.tests_eq]
  have h := renegarProjectionStep_reads (source := source) (B := p.degree) (W := p.weight)
    (workspace := workspace) (clock := clock) (saved := renegarImportRetained shape) S hd
    p.evenDegree_even hBound hDegree hWeight hn hm hD degrees word gram hFlat hPrecision input hRead
    (fun i hi => eqW i ▸ hWork i hi) (fun i hi => eqW i ▸ hClock i hi)
  let T' := renegarProjectionStepSchedule source q base b n S.tests p.evenDegree t L
    p.weight workspace clock (renegarImportRetained shape)
  have eqT : T = T' := by
    unfold T renegarProjectionStage
    dsimp only
    rw [renegarBlockWidthFromRight_eq shape active, desc.tests_eq]
  have e : T.contents input T.depth = T'.contents input T'.depth := by
    have hL : T.literalCount = source.literalCount := rfl
    have hR : T'.literalCount = source.literalCount := rfl
    have he := stageInputContents_congr (T := T) (U := T') (n := source.literalCount) eqT
      hL hR input
    exact he
  rw [e]
  exact h

end RelativizedClasses
