import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.RecoveredChart.Bank
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.RecoveredChart.Transfer
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.DefaultRead

/-! # Every chart packet reads the recovered exact real sign rows -/

namespace RelativizedClasses

open PolynomialSystems

private theorem prefixRoute_read (U : LayerSchedule) {width : ℕ} (offset : ℕ)
    (input : Fin U.literalCount → Bool) (i : Fin width) :
    let T := U.routeInto (bitSource width) (fun j => .copy (offset + j))
    T.contents input T.depth i.val = U.contents input U.depth (offset + i.val) := by
  intro T
  let load := fun j => AddressedGate.copy (offset + j)
  have h := congrFun (LayerSchedule.routeInto_contents U (bitSource width) load input) i.val
  exact h.trans (bitSource_contents _ i)

/-- The gathered chart bit is the corresponding bit after the recovery work registers. -/
theorem qeRecoveredChartWorker_bit (S : LayerSchedule) (m n d rowStart chart : ℕ)
    (input : Fin S.literalCount → Bool) (i : Fin (qeRecoveredChartPacketWidth m n d)) :
    let U := recoveryAugmentedChart S m n d rowStart chart
    let T := qeRecoveredChartWorker S m n d rowStart chart
    T.contents input T.depth i.val = U.contents input U.depth (2 ^ recoveryChartWordExponent n
      d + i.val) := by
  intro U T
  exact prefixRoute_read U (2 ^ recoveryChartWordExponent n d) input i

/-- Recover every chart's sign rows from the projected profile and retain the input registers. -/
theorem qeRecoveredChartBank_reads {blocks : List RealBlock} {block : RealBlock}
    {source : LayerSchedule} {d rowStart workspace clock : ℕ}
    (S : BlockState (blocks ++ [block])) (base : Fin (quantifiedVariableCount blocks + 1) → ℝ)
    (hd : 1 < d) (he : Even d) (hDegree : ∀ i, (S.polynomial i).totalDegree ≤ d - 1)
    (input : Fin source.literalCount → Bool)
    (hRead : ∀ bit : Fin (1 + 2 * (S.eliminateLastAugmented d hd he hDegree).tests),
      source.contents input source.depth (rowStart + bit.val) =
        qeRetainedRowBits ((S.eliminateLastAugmented d hd he hDegree).signVector base) bit) :
    let n := block.2
    let slots := recoveryChartSlots n d
    let packet := qeRecoveredChartPacketWidth S.tests n d
    let charts := (samplingShapeOrdinal S.tests n d).size
    let W := qeRecoveredChartWorker (bitSource source.width) S.tests n d rowStart
    let T := qeRecoveredChartBank source S.tests n d rowStart workspace clock
    (∀ i < max 1 charts, (W i).width ≤ workspace ∧ (W i).depth ≤ clock) →
    (∀ s : SamplingShape S.tests n d, SamplingRecoveredRows (S.lastFiberPolynomials base) s slots
      (samplingTruthFoldChartRead slots 0 (T.contents input T.depth) s)) ∧
    (∀ i : Fin source.width, T.contents input T.depth (charts * packet + i.val) =
      source.contents input source.depth i.val) := by
  intro n slots packet charts W T hBounds
  let A := bitSource source.width
  let B := projectionPrefixBank A charts packet workspace clock W
  let args : Fin A.literalCount → Bool := fun i => source.contents input source.depth i.val
  have hCopy : A.contents args 0 = source.contents input source.depth := by
    funext i
    by_cases h : i < source.width
    · exact bitSource_contents args ⟨i, h⟩
    · exact (contents_zero_outside A args 0 i h).trans (contents_zero_outside source input
        source.depth i h).symm
  obtain ⟨hChartPrefix, hKeep⟩ :=
    qeProjectionFrame_read source B (charts * packet) 0 source.width input B.resultCount_le
  refine ⟨?_, fun i => (hKeep i).trans (congrArg (source.contents input source.depth)
    (Nat.zero_add _))⟩
  intro s
  let chart := (samplingShapeOrdinal S.tests n d).index s
  have hRead' (i : Fin (1 + 2 * (S.eliminateLastAugmented d hd he hDegree).tests)) :
      A.contents args A.depth (rowStart + i.val) =
        qeRetainedRowBits ((S.eliminateLastAugmented d hd he hDegree).signVector base) i :=
    (congrFun hCopy _).trans (hRead i)
  have hRecovery := (S.recoveryAugmentedChart_spec base hd he hDegree A args rowStart hRead' s).2
  refine hRecovery.transfer fun j hj => ?_
  let bit : Fin packet := ⟨j, hj⟩
  let k : Fin (charts * packet) := ⟨chart.val * packet + j, block_address_lt chart bit⟩
  rw [samplingTruthFoldChartRead, Nat.zero_add, Nat.mul_assoc]
  change T.contents input T.depth k.val = _
  refine (hChartPrefix k).trans ?_
  have h := projectionPrefixBank_read (S := A) W args (fun _ => rfl) (fun _ => rfl)
    (fun i hi => (hBounds i hi).1) (fun i hi => (hBounds i hi).2) chart bit
  have hArgs : (fun i : Fin (W chart.val).literalCount => A.contents args A.depth i.val) = args :=
    funext (fun i => bitSource_contents args i)
  rw [hArgs] at h
  exact h.trans (qeRecoveredChartWorker_bit A S.tests n d rowStart chart.val args bit)

end RelativizedClasses
