import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.AcceptedProfiles

/-! # Meaning and count of the terminal accepted profiles -/

namespace RelativizedClasses

open PolynomialSystems

/-- Acceptance of the representative rows gives the exact free truth set and the chart row bound. -/
theorem qeFreeAcceptedOutput_rows (S : BlockState []) {D d slots q chartBase : ℕ}
    (hDegree : ∀ i, (S.polynomial i).totalDegree ≤ D)
    (hd : 1 < d) (he : Even d) (hD : D ≤ d - 1)
    (read flag : ℕ → Bool) (truth : (Fin (S.tests * (D + 1)) → SignType) → Bool)
    (hTruth : ∀ x, truth (indexedSignProfile (S.freeProjectionDerivatives D) (x 0)) = true
      ↔ S.truth x) :
    let m := S.tests * (D + 1)
    let count := samplingTruthFoldRowCount m 1 d slots
    let charts := fun s : SamplingShape m 1 d => samplingTruthFoldChartRead slots chartBase read s
    let items := qeFreeSignCandidates q m d chartBase read flag
    let rows := qeAcceptedRows items
    count ≤ 2 ^ q →
    (∀ s, SamplingRecoveredRows (S.freeChartTests D) s slots (charts s)) →
    (∀ s (r : Fin slots), flag (samplingTruthFoldRowIndex s r).val =
      (samplingRecoveredRowUsable m 1 d (charts s) r.val &&
        truth (samplingRecoveredInputProfile m 1 d (charts s) r.val))) →
    (∀ i, count ≤ i → flag i = false) →
    (∀ x, (indexedSignDNF (S.freeProjectionDerivatives D) rows).holds x ↔ S.truth (fun _ => x)) ∧
      rows.length ≤ count := by
  intro m count charts items rows hCount hRead hFlag hPad
  have hAccepted := qeFreeAcceptedProfiles_spec (D := D) (d := d) (capacity := slots) (q := q)
    (chartBase := chartBase) S he hDegree (hD.trans (Nat.sub_le _ _)) read flag truth hTruth
    hCount hRead hFlag hPad
  exact ⟨S.freeChartOutput_holds (degree := D) (d := d) hDegree hd he hD rows hAccepted,
    qeAcceptedRows_length_le_of_padding (limit := count) items (fun i hi => hPad i.val hi)⟩

end RelativizedClasses
