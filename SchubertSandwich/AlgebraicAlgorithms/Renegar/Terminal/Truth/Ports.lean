import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Truth.Rows
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Acceptance

/-! # Preserve the derivative row certificates through truth evaluation and masking -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

/-- Read the correctly masked truth flags and the carried chart registers. -/
theorem qeFreeAcceptance_transfer {R previous : LayerSchedule} {q m D d metadataBase kept
    workspace clock : ℕ}
    (input : Fin R.literalCount → Bool) (metadata : Fin kept → Bool)
    {g : Fin (m * (D + 1)) → MvPolynomial (Fin 1) ℝ}
    (hLiteral : previous.literalCount = 1 + 2 * m + kept) (hResult : previous.resultCount = 1) :
    let tests := m * (D + 1)
    let slots := recoveryChartSlots 1 d
    let count := samplingTruthFoldRowCount tests 1 d slots
    let W i := qeFreeTruthChild (bitSource R.width) previous m D d metadataBase i kept
    let original := R.contents input R.depth
    let U := qeFreeTruthRows R previous m D d metadataBase kept workspace clock
    let A := qeFreeAcceptance U q tests d
    let read := A.contents input A.depth
    let base := 3 * 2 ^ q + count
    let charts := fun s : SamplingShape tests 1 d => samplingTruthFoldChartRead slots base read s
    let truth (profile : Fin tests → SignType) := previous.contents
      (fun i => qeTruthInputBit (fun j => profile (freeChartZeroDerivativeIndex D j)) metadata
        i.val) previous.depth 0
    count ≤ 2 ^ q →
    (∀ s : SamplingShape tests 1 d, SamplingRecoveredRows g s slots
      (samplingTruthFoldChartRead slots 0 original s)) →
    (∀ i : Fin kept, original (metadataBase + i.val) = metadata i) →
    (∀ i < max 1 count, (W i).width ≤ workspace ∧ (W i).depth ≤ clock) →
    (∀ s, SamplingRecoveredRows g s slots (charts s)) ∧
    (∀ s (r : Fin slots), read (samplingTruthFoldRowIndex s r).val =
      (samplingRecoveredRowUsable tests 1 d (charts s) r.val &&
        truth (samplingRecoveredInputProfile tests 1 d (charts s) r.val))) ∧
    (∀ i : Fin (2 ^ q), count ≤ i.val → read i.val = false) ∧
    ∀ j, read (base + j) = original j := by
  intro tests slots count W original U A read base charts truth hCount hRows hMeta hFits
  obtain ⟨hChild, hKept⟩ := qeFreeTruthRows_reads (source := R) (previous := previous)
    (m := m) (D := D) (d := d) (metadataBase := metadataBase) (workspace := workspace)
      (clock := clock)
    input metadata hLiteral hResult hMeta hRows hFits
  obtain ⟨hKeep, hFlag, hPad⟩ := qeFreeAcceptance_reads U (q := q) (tests := tests)
    (d := d) input original truth hCount hKept hChild
  have hChart (s : SamplingShape tests 1 d) :
      charts s = samplingTruthFoldChartRead slots 0 original s := by
    funext j
    simp only [charts, samplingTruthFoldChartRead, Nat.zero_add, Nat.add_assoc]
    exact hKeep _
  exact ⟨fun s => (hChart s).symm ▸ hRows s, fun s r => by
    rw [hChart]; exact hFlag s r, hPad, hKeep⟩

end RelativizedClasses
