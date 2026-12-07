import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Frame
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Projection.FrameRead

/-! # The terminal chart bank preserves the projection state and all its literals -/

namespace RelativizedClasses

open PolynomialSystems

/-- Recover the terminal chart rows and retain the original coefficient register reads. -/
theorem renegarTerminalChartPorts {A : LayerSchedule} (limit stage : ℕ) (shape : RealQEShape)
    (within : stage ≤ limit) (budget : RenegarTerminalBudget) (S : BlockState [])
    (description : (renegarAugmentedParameters (limit + 1) shape stage).Describes S)
    (literal : ℕ → Bool)
    (hInput : SamplingLiftCoefficientReader (renegarSturmWordExponent (limit + 1) shape)
      (A.contents (fun i => literal i.val) A.depth)
      (fun i => radixPolynomial (renegarSturmRadix (limit + 1) shape) (S.polynomial i))) :
    let p := renegarAugmentedParameters (limit + 1) shape stage
    let q := renegarSturmWordExponent (limit + 1) shape
    let base := renegarSturmRadix (limit + 1) shape
    let t := renegarBlockScale shape
    let tests := S.tests * (p.degree + 1)
    let d := p.evenDegree
    let slots := recoveryChartSlots 1 d
    let poly := renegarTerminalPolynomialOrigin tests d
    let Q := qeFreeProjectedSignFrame A q S.tests p.degree d base t (freeChartShapeSize t stage)
      (freeChartWeight p.weight p.degree) budget.projectionWorkspace budget.projectionClock
    let R := qeRecoveredChartBank Q tests 1 d 0 budget.chartWorkspace budget.chartClock
    (∀ i < max 1 (qeFreeProjectionCount tests d),
      let W := qeFreeProjectionColumnWorker A q S.tests p.degree d base t (freeChartShapeSize
        t stage)
        (freeChartWeight p.weight p.degree) i
      W.width ≤ budget.projectionWorkspace ∧ W.depth ≤ budget.projectionClock) →
    (∀ i < max 1 (samplingShapeOrdinal tests 1 d).size,
      let W := qeRecoveredChartWorker (bitSource Q.width) tests 1 d 0 i
      W.width ≤ budget.chartWorkspace ∧ W.depth ≤ budget.chartClock) →
    (∀ s : SamplingShape tests 1 d, SamplingRecoveredRows (S.freeChartTests p.degree) s slots
      (samplingTruthFoldChartRead slots 0 (R.contents (fun i => literal i.val) R.depth) s)) ∧
    ∀ i : Fin A.width, R.contents (fun j => literal j.val) R.depth (poly + i.val) =
      A.contents (fun j => literal j.val) A.depth i.val := by
  intro p q base t tests d slots poly Q R hProjection hCharts
  let input (i : Fin A.literalCount) := literal i.val
  let qInput (i : Fin Q.literalCount) := literal i.val
  let signCount := 1 + 2 * qeFreeProjectionCount tests d
  let chartSize := qeRecoveredChartBankWidth tests 1 d
  obtain ⟨hProfile, hRetain⟩ :=
    qeFreeProjectedSignFrame_reads (source := A) (workspace := budget.projectionWorkspace)
      (clock := budget.projectionClock) limit stage shape within S description input hInput
      (fun i hi => (hProjection i hi).1) (fun i hi => (hProjection i hi).2)
  obtain ⟨hRows, hSave⟩ :=
    qeFreeRecoveredChartBank_reads (source := Q) (d := d) (rowStart := 0)
      (workspace := budget.chartWorkspace) (clock := budget.chartClock) S p.degree qInput
      (fun j => by
        have h := hProfile j
        change Q.contents qInput Q.depth j.val =
          qeRetainedRowBits (samplingAugmentedProjectedSigns freeChartSplitEquiv
            (S.freeChartIntegerTests p.degree) d (fun i : Fin 0 => i.elim0)) j at h
        exact (congrArg (Q.contents qInput Q.depth) (Nat.zero_add j.val)).trans h) hCharts
  refine ⟨hRows, fun i => ?_⟩
  have hWidthQ : signCount + A.width ≤ Q.width := Q.resultCount_le
  let j : Fin Q.width := ⟨signCount + i.val, (Nat.add_lt_add_left i.isLt signCount).trans_le
    hWidthQ⟩
  have hs : R.contents (fun a => literal a.val) R.depth (chartSize + (signCount + i.val)) =
      Q.contents qInput Q.depth (signCount + i.val) := hSave j
  have hb : poly + i.val = chartSize + (signCount + i.val) := Nat.add_assoc _ _ _
  rw [hb]
  exact hs.trans (hRetain i)

end RelativizedClasses
