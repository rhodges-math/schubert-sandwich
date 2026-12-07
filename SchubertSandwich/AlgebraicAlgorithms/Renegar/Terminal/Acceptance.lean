import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.FinalAcceptedFrame
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.AcceptedProfiles
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.RecoveredChart.Bank

/-! # Preserve the free-chart profile table while marking the accepted rows -/

namespace RelativizedClasses

open Complexity PolynomialSystems MvPolynomial

/-- Mask the free chart truth bits by row usability and preserve the chart inputs. -/
abbrev qeFreeAcceptance (S : LayerSchedule) (q tests d : ℕ) : LayerSchedule :=
  let count := samplingTruthFoldRowCount tests 1 d (recoveryChartSlots 1 d)
  qeFinalAcceptedFrame S q count count (samplingTruthFoldStride tests 1 d)
    (samplingTruthFoldDenominatorBit 1 d)

/-- Read whether each chart row is usable and true, and preserve the chart data. -/
theorem qeFreeAcceptance_reads (S : LayerSchedule) {q tests d : ℕ} (input : Fin S.literalCount
    → Bool)
    (chartRead : ℕ → Bool) (truth : (Fin tests → SignType) → Bool) :
    let slots := recoveryChartSlots 1 d
    let count := samplingTruthFoldRowCount tests 1 d slots
    let before := S.contents input S.depth
    let A := qeFreeAcceptance S q tests d
    let after := A.contents input A.depth
    let base := 3 * 2 ^ q + count
    let localRead := fun s : SamplingShape tests 1 d => samplingTruthFoldChartRead slots 0
      chartRead s
    count ≤ 2 ^ q →
    (∀ i, before (count + i) = chartRead i) →
    (∀ s (r : Fin slots), samplingRecoveredRowUsable tests 1 d (localRead s) r.val = true →
      before (samplingTruthFoldRowIndex s r).val =
        truth (samplingRecoveredInputProfile tests 1 d (localRead s) r.val)) →
    (∀ i, after (base + i) = chartRead i) ∧
    (∀ s (r : Fin slots), after (samplingTruthFoldRowIndex s r).val =
      (samplingRecoveredRowUsable tests 1 d (localRead s) r.val &&
        truth (samplingRecoveredInputProfile tests 1 d (localRead s) r.val))) ∧
    (∀ i : Fin (2 ^ q), count ≤ i.val → after i.val = false) := by
  intro slots count before A after base localRead hCount hChart hTruth
  obtain ⟨hFlags, hSaved⟩ := qeFinalAcceptedFrame_reads S (q := q) (rows := count)
    (chartBase := count) (stride := samplingTruthFoldStride tests 1 d)
    (denominator := samplingTruthFoldDenominatorBit 1 d) input
  refine ⟨fun i => ?_, fun s r => ?_, fun i hi => (hFlags i).trans (ite_eq_right (not_lt_of_ge hi))⟩
  · change after (3 * 2 ^ q + count + i) = chartRead i
    rw [Nat.add_assoc]
    exact (hSaved (count + i)).trans (hChart i)
  · let row := samplingTruthFoldRowIndex s r
    have h : after row.val = if row.val < count then
        chartTruthFoldSlotFlag before count (samplingTruthFoldStride tests 1 d)
          (samplingTruthFoldDenominatorBit 1 d) 0 false row.val else false :=
      hFlags (row.castLE hCount)
    rw [ite_eq_left row.isLt, samplingTruthFoldSlotFlag_at before count 0 false s r] at h
    have hLocal : samplingTruthFoldChartRead slots count before s = localRead s := by
      funext bit
      simp only [localRead, samplingTruthFoldChartRead, Nat.zero_add, Nat.add_assoc, hChart]
    simp only [hLocal, Bool.false_eq_true, ite_false, Nat.zero_add] at h
    rw [h]
    cases hUse : samplingRecoveredRowUsable tests 1 d (localRead s) r.val
    · rfl
    · rw [hTruth s r hUse]

end RelativizedClasses
