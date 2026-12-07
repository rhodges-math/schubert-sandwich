import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.RecoveredChart.Bank
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.RecoveredChart.Transfer

/-! # Pack the recovered root rows and retain the complete source -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private theorem copiedRegisterPrefix (source : LayerSchedule) (start width : ℕ)
    (input : Fin source.literalCount → Bool) (i : Fin width) :
    let T := source.routeInto (bitSource width) (fun j => AddressedGate.copy (start + j))
    T.contents input T.depth i.val = source.contents input source.depth (start + i.val) := by
  intro T
  let load := fun j => AddressedGate.copy (start + j)
  have h := congrFun (LayerSchedule.routeInto_contents source (bitSource width) load input) i.val
  exact h.trans (bitSource_contents _ i)

/-- Gather each packet bit at its exact offset in the chart recovery output. -/
theorem qeRecoveredChartWorker_packetBit (S : LayerSchedule) (m n d rowStart chart : ℕ)
    (input : Fin S.literalCount → Bool) (i : Fin (qeRecoveredChartPacketWidth m n d)) :
    let U := recoveryAugmentedChart S m n d rowStart chart
    let T := qeRecoveredChartWorker S m n d rowStart chart
    T.contents input T.depth i.val = U.contents input U.depth (2 ^ recoveryChartWordExponent
      n d + i.val) :=
  copiedRegisterPrefix (recoveryAugmentedChart S m n d rowStart chart)
    (2 ^ recoveryChartWordExponent n d) (qeRecoveredChartPacketWidth m n d) input i

/-- Gather the recovery packets in chart order and copy all source registers into the suffix. -/
theorem qeRecoveredChartBank_packed (source : LayerSchedule) (m n d rowStart workspace clock : ℕ)
    (input : Fin source.literalCount → Bool) :
    let charts := (samplingShapeOrdinal m n d).size
    let packet := qeRecoveredChartPacketWidth m n d
    let A := bitSource source.width
    let args : Fin A.literalCount → Bool := fun i => source.contents input source.depth i.val
    let W := qeRecoveredChartWorker A m n d rowStart
    let T := qeRecoveredChartBank source m n d rowStart workspace clock
    (∀ i < max 1 charts, (W i).width ≤ workspace ∧ (W i).depth ≤ clock) →
    (∀ (s : Fin charts) (bit : Fin packet),
      let U := recoveryAugmentedChart A m n d rowStart s.val
      T.contents input T.depth (s.val * packet + bit.val) =
        U.contents args U.depth (2 ^ recoveryChartWordExponent n d + bit.val)) ∧
    (∀ i : Fin source.width, T.contents input T.depth (charts * packet + i.val) =
      source.contents input source.depth i.val) := by
  intro charts packet A args W T hBounds
  let B := projectionPrefixBank A charts packet workspace clock W
  obtain ⟨hChartPrefix, hKeep⟩ :=
    qeProjectionFrame_read source B (charts * packet) 0 source.width input B.resultCount_le
  refine ⟨?_, fun i => (hKeep i).trans (congrArg (source.contents input source.depth)
    (Nat.zero_add _))⟩
  intro s bit U
  let k : Fin (charts * packet) := ⟨s.val * packet + bit.val, block_address_lt s bit⟩
  refine (hChartPrefix k).trans ?_
  have h := projectionPrefixBank_read (S := A) W args (fun _ => rfl) (fun _ => rfl)
    (fun i hi => (hBounds i hi).1) (fun i hi => (hBounds i hi).2) s bit
  have hArgs : (fun i : Fin (W s.val).literalCount => A.contents args A.depth i.val) = args :=
    funext (fun i => bitSource_contents args i)
  rw [hArgs] at h
  exact h.trans (qeRecoveredChartWorker_packetBit A m n d rowStart s.val args bit)

/-- Transfer each recovery circuit's sign-row specification to its packed chart slot. -/
theorem qeRecoveredChartBank_rows {m n d : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ)
    (source : LayerSchedule) (rowStart workspace clock : ℕ) (input : Fin source.literalCount
      → Bool) :
    let slots := recoveryChartSlots n d
    let charts := (samplingShapeOrdinal m n d).size
    let packet := qeRecoveredChartPacketWidth m n d
    let A := bitSource source.width
    let args : Fin A.literalCount → Bool := fun i => source.contents input source.depth i.val
    let W := qeRecoveredChartWorker A m n d rowStart
    let T := qeRecoveredChartBank source m n d rowStart workspace clock
    (∀ i < max 1 charts, (W i).width ≤ workspace ∧ (W i).depth ≤ clock) →
    (∀ s : SamplingShape m n d,
      let U := recoveryAugmentedChart A m n d rowStart ((samplingShapeOrdinal m n d).index s).val
      SamplingRecoveredRows g s slots (fun i => U.contents args U.depth (2 ^
        recoveryChartWordExponent n d + i))) →
    (∀ s : SamplingShape m n d,
      SamplingRecoveredRows g s slots (samplingTruthFoldChartRead slots 0 (T.contents input
        T.depth) s)) ∧
    (∀ i : Fin source.width, T.contents input T.depth (charts * packet + i.val) =
      source.contents input source.depth i.val) := by
  intro slots charts packet A args W T hBounds hRows
  obtain ⟨hRead, hRetain⟩ := qeRecoveredChartBank_packed source m n d rowStart workspace clock
    input hBounds
  refine ⟨?_, hRetain⟩
  intro s
  apply (hRows s).transfer
  intro i hi
  let chart := (samplingShapeOrdinal m n d).index s
  let bit : Fin packet := ⟨i, hi⟩
  rw [samplingTruthFoldChartRead, Nat.zero_add, Nat.mul_assoc]
  exact hRead chart bit

end RelativizedClasses
