import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Truth.Child
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Truth.RowFrame
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Truth.QuantifiedResources
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Truth.QuantifiedProfileFlags

/-! # Evaluate the free-state Boolean predicate at the chart's derivative profiles -/

namespace RelativizedClasses

open Complexity PolynomialSystems MvPolynomial

/-- Evaluate the preceding predicate on each free chart row and retain the source registers. -/
abbrev qeFreeTruthRows (source previous : LayerSchedule) (m D d metadata kept workspace clock : ℕ) :
    LayerSchedule :=
  let tests := m * (D + 1)
  let count := samplingTruthFoldRowCount tests 1 d (recoveryChartSlots 1 d)
  let worker := fun row => qeFreeTruthChild (bitSource source.width) previous m D d metadata
    row kept
  qeTruthRowFrame source count workspace clock worker

/-- Read the predicate on each usable free row and the unchanged registers in the suffix. -/
theorem qeFreeTruthRows_reads {source previous : LayerSchedule} {m D d metadataBase kept
    workspace clock : ℕ}
    (input : Fin source.literalCount → Bool) (metadata : Fin kept → Bool)
    {g : Fin (m * (D + 1)) → MvPolynomial (Fin 1) ℝ}
    (hLiteral : previous.literalCount = 1 + 2 * m + kept) (hResult : previous.resultCount = 1)
    (hMeta : ∀ i : Fin kept, source.contents input source.depth (metadataBase + i.val)
      = metadata i) :
    let tests := m * (D + 1)
    let slots := recoveryChartSlots 1 d
    let count := samplingTruthFoldRowCount tests 1 d slots
    let worker := fun row => qeFreeTruthChild (bitSource source.width) previous m D d
      metadataBase row kept
    let read := source.contents input source.depth
    let T := qeFreeTruthRows source previous m D d metadataBase kept workspace clock
    let result := T.contents input T.depth
    (∀ s : SamplingShape tests 1 d, SamplingRecoveredRows g s slots (samplingTruthFoldChartRead
      slots 0 read s)) →
    (∀ i < max 1 count, (worker i).width ≤ workspace ∧ (worker i).depth ≤ clock) →
    (∀ (s : SamplingShape tests 1 d) (r : Fin slots),
      let chart := samplingTruthFoldChartRead slots 0 read s
      samplingRecoveredRowUsable tests 1 d chart r.val = true →
      let profile := samplingRecoveredInputProfile tests 1 d chart r.val
      result (samplingTruthFoldRowIndex s r).val =
        previous.contents (fun i => qeTruthInputBit
          (fun j => profile (freeChartZeroDerivativeIndex D j)) metadata i.val) previous.depth 0) ∧
    ∀ i, result (count + i) = read i := by
  intro tests slots count worker read T result hRows hBounds
  let B := bitSource source.width
  let args (i : Fin B.literalCount) := read i.val
  have hArgs : B.contents args 0 = read := by
    funext i
    by_cases hi : i < source.width
    · exact bitSource_contents args ⟨i, hi⟩
    · exact (contents_zero_outside B args 0 i hi).trans (contents_zero_outside source input
        source.depth i hi).symm
  have hMeta' (i : Fin kept) : B.contents args B.depth (metadataBase + i.val) = metadata i :=
    (congrFun hArgs _).trans (hMeta i)
  obtain ⟨hChild, hKeep⟩ := qeTruthRowFrame_read source worker input (fun _ => rfl)
    (fun _ => hResult) (fun i hi => (hBounds i hi).1) (fun i hi => (hBounds i hi).2)
  refine ⟨?_, hKeep⟩
  intro s r chart hUse profile
  let row := samplingTruthFoldRowIndex s r
  exact (hChild row).trans (qeFreeTruthChild_bit B previous m D d metadataBase row.val kept
    args profile
    metadata hLiteral (fun i => hArgs.symm ▸ (hRows s).inputFlags r hUse i) hMeta')

end RelativizedClasses
