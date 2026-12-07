import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.CircuitChart
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.Core

/-! # Exact output of the circuit for the last real block -/

namespace PolynomialSystems

open RelativizedClasses

variable {blocks : List RealBlock} {block : RealBlock}

/-- An exact recovered source and its inherited row values give the augmented block truth bit. -/
theorem BlockState.lastFoldCircuit_eq_true (S : BlockState (blocks ++ [block]))
    (base : Fin (quantifiedVariableCount blocks + 1) → ℝ)
    {d q capacity : ℕ} (hd : 1 < d) (he : Even d)
    (hDegree : ∀ i, (S.polynomial i).totalDegree ≤ d - 1)
    (hSlots : samplingTruthFoldRowCount S.tests block.2 d capacity ≤ 2 ^ q)
    (truth : (Fin S.tests → SignType) → Bool) (hTruth : S.SignTruth truth)
    (source : LayerSchedule) (rows truths : ℕ) (input : Fin source.literalCount → Bool)
    (hRows : ∀ s : SamplingShape S.tests block.2 d,
      SamplingRecoveredRows (S.lastFiberPolynomials base) s capacity
        (samplingTruthFoldChartRead capacity rows (source.contents input source.depth) s))
    (hValue : ∀ (s : SamplingShape S.tests block.2 d) (row : Fin capacity),
      let read := source.contents input source.depth
      let localRead := samplingTruthFoldChartRead capacity rows read s
      samplingRecoveredRowUsable S.tests block.2 d localRead row.val = true →
        read (truths + (samplingTruthFoldRowIndex s row).val) =
          truth (samplingRecoveredInputProfile S.tests block.2 d localRead row.val)) :
    let C := chartTruthFoldCircuit source q (samplingTruthFoldRowCount S.tests block.2 d capacity)
      rows (samplingTruthFoldStride S.tests block.2 d) (samplingTruthFoldDenominatorBit block.2 d)
      truths (samplingTruthFoldUniversal block.1)
    C.contents input C.depth 0 = true ↔ (S.eliminateLastAugmented d hd he hDegree).truth base := by
  intro C
  have hCircuit := samplingTruthFoldCircuit_eq_fold source hSlots rows truths block.1 input
    truth hValue
  rw [hCircuit]
  exact S.lastFold_eq_true base hd he hDegree truth hTruth _ hRows

end PolynomialSystems
