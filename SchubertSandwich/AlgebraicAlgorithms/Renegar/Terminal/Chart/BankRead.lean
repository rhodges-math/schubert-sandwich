import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.RecoveredChart.BankLayoutRead
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.Recovery
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.ProjectInputSplit

/-! # Read the final derivative chart bank at the empty base -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

/-- Recover the free chart sign rows from the augmented profile and retain the source. -/
theorem qeFreeRecoveredChartBank_reads {source : LayerSchedule} {d rowStart workspace clock : ℕ}
    (S : BlockState []) (D : ℕ) (input : Fin source.literalCount → Bool)
    (hRead :
      let m := S.tests * (D + 1)
      let g := S.freeChartIntegerTests D
      let base : Fin 0 → ℝ := fun i => i.elim0
      ∀ bit : Fin (1 + 2 * ((samplingProjectionOrdinal m 1 d).size + (sparseProjectionOrdinal
        m 1 d).size)),
        source.contents input source.depth (rowStart + bit.val) =
          qeRetainedRowBits (samplingAugmentedProjectedSigns freeChartSplitEquiv g d base) bit) :
    let m := S.tests * (D + 1)
    let slots := recoveryChartSlots 1 d
    let charts := (samplingShapeOrdinal m 1 d).size
    let packet := qeRecoveredChartPacketWidth m 1 d
    let W := qeRecoveredChartWorker (bitSource source.width) m 1 d rowStart
    let T := qeRecoveredChartBank source m 1 d rowStart workspace clock
    (∀ i < max 1 charts, (W i).width ≤ workspace ∧ (W i).depth ≤ clock) →
    (∀ s : SamplingShape m 1 d,
      SamplingRecoveredRows (S.freeChartTests D) s slots
        (samplingTruthFoldChartRead slots 0 (T.contents input T.depth) s)) ∧
    (∀ i : Fin source.width, T.contents input T.depth (charts * packet + i.val) =
      source.contents input source.depth i.val) := by
  intro m slots charts packet W T hBounds
  let A := bitSource source.width
  let args : Fin A.literalCount → Bool := fun i => source.contents input source.depth i.val
  let base : Fin 0 → ℝ := fun i => i.elim0
  let g := S.freeChartIntegerTests D
  let real := samplingSpecialize (fun j => splitBlockPolynomial freeChartSplitEquiv (g j)) base
  have hReal : real = S.freeChartTests D := S.freeChartTests_specialize D
  have hInput : ∀ bit : Fin (1 + 2 * ((samplingProjectionOrdinal m 1 d).size +
    (sparseProjectionOrdinal m 1 d).size)),
      A.contents args A.depth (rowStart + bit.val) =
        qeRetainedRowBits (samplingAugmentedProjectedSigns freeChartSplitEquiv g d base) bit
          := fun bit =>
    (congrFun (sturmCopySource_contents source input) _).trans (hRead bit)
  apply qeRecoveredChartBank_rows (S.freeChartTests D) source rowStart workspace clock input hBounds
  intro s U
  have hOut : SamplingChartRecovery real s A args rowStart :=
    recoveryAugmentedProjectedChart_spec freeChartSplitEquiv g base A args rowStart hInput s
  unfold SamplingChartRecovery at hOut
  let read := fun i => U.contents args U.depth (2 ^ recoveryChartWordExponent 1 d + i)
  have hRows : SamplingRecoveredRows real s slots read := hOut.2
  exact Eq.mp (congrArg (fun polynomials => SamplingRecoveredRows polynomials s slots read)
    hReal) hRows

end RelativizedClasses
