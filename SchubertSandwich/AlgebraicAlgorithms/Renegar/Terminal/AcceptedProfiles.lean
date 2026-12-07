import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.Semantics
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.CircuitChart

/-! # Accepted free rows describe exactly the true derivative sign cells -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

/-- In the flat bank, a row begins independently of its chart address. -/
def qeFlatChartProfile (m n d chartBase row : ℕ) (read : ℕ → Bool) : Fin m → SignType :=
  samplingRecoveredInputProfile m n d
    (fun i => read (chartBase + row * samplingTruthFoldStride m n d + i)) 0

/-- A packed row index reads the same signs as the corresponding row of its chart. -/
theorem qeFlatChartProfile_at {m n d capacity : ℕ} (chartBase : ℕ)
    (s : SamplingShape m n d) (row : Fin capacity) (read : ℕ → Bool) :
    qeFlatChartProfile m n d chartBase (samplingTruthFoldRowIndex s row).val read =
      samplingRecoveredInputProfile m n d (samplingTruthFoldChartRead capacity chartBase read
        s) row.val := by
  funext i
  simp only [qeFlatChartProfile, samplingRecoveredInputProfile, samplingRecoveredRowSign,
    samplingRecoveredRowStart, samplingTruthFoldChartRead, samplingTruthFoldRowIndex,
    sturmProjectionSignAddress, Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.add_assoc]

/-- Pair a candidate row's acceptance flag with its stored derivative sign profile. -/
abbrev qeFreeSignCandidates (q m d chartBase : ℕ) (read flag : ℕ → Bool) :
    Fin (2 ^ q) → QESignCandidate m :=
  fun i => (flag i.val, qeFlatChartProfile m 1 d chartBase i.val read)

/-- Characterize acceptance by realization at a sample point satisfying the terminal state. -/
theorem qeFreeAcceptedProfiles_spec (S : BlockState []) {D d capacity q chartBase : ℕ}
    (he : Even d) (hDegree : ∀ i, (S.polynomial i).totalDegree ≤ D) (hCap : D ≤ d)
    (read flag : ℕ → Bool) (truth : (Fin (S.tests * (D + 1)) → SignType) → Bool)
    (hTruth : ∀ y, truth (indexedSignProfile (S.freeProjectionDerivatives D) (y 0)) = true
      ↔ S.truth y) :
    let m := S.tests * (D + 1)
    let g := S.freeChartTests D
    let charts := fun s : SamplingShape m 1 d => samplingTruthFoldChartRead capacity
      chartBase read s
    let count := samplingTruthFoldRowCount m 1 d capacity
    let items := qeFreeSignCandidates q m d chartBase read flag
    count ≤ 2 ^ q →
    (∀ s, SamplingRecoveredRows g s capacity (charts s)) →
    (∀ s (r : Fin capacity), flag (samplingTruthFoldRowIndex s r).val =
      (samplingRecoveredRowUsable m 1 d (charts s) r.val &&
        truth (samplingRecoveredInputProfile m 1 d (charts s) r.val))) →
    (∀ i, count ≤ i → flag i = false) →
    ∀ profile, profile ∈ qeAcceptedRows items ↔
      ∃ x ∈ sampleBlockPoints g d, S.truth x ∧ indexedSignProfile (S.freeProjectionDerivatives D)
        (x 0) = profile := by
  intro m g charts count items hCount hRead hFlag hPad profile
  have hG (i : Fin m) : (g i).totalDegree ≤ d := (S.freeChartTests_degree hDegree i).trans hCap
  have hSign (x : Fin 1 → ℝ) :
      (fun i : Fin m => SignType.sign (aeval x (g i))) =
        indexedSignProfile (S.freeProjectionDerivatives D) (x 0) := by
    funext i
    simp only [g, BlockState.freeChartTests_eval, indexedSignProfile]
  rw [mem_qeAcceptedRows]
  constructor
  · rintro ⟨j, hj, hProfile⟩
    have hj' : j.val < count := by
      by_contra! h
      have hFalse := hPad j.val h
      change flag j.val = true at hj
      rw [hFalse] at hj
      cases hj
    let i : Fin count := ⟨j.val, hj'⟩
    obtain ⟨s, r, hi⟩ := samplingTruthFoldRowIndex_surjective i
    have hAt : (samplingTruthFoldRowIndex s r).val = j.val := congrArg Fin.val hi
    change flag j.val = true at hj
    rw [← hAt, hFlag, Bool.and_eq_true] at hj
    obtain ⟨root, _, hRow⟩ := samplingRecoveredUsable_sound g he hG s (charts s) (hRead s) r hj.1
    have hEq : samplingRecoveredInputProfile m 1 d (charts s) r.val =
        indexedSignProfile (S.freeProjectionDerivatives D) ((root.point g) 0) := hRow.trans
          (hSign _)
    have hProfile' : samplingRecoveredInputProfile m 1 d (charts s) r.val = profile := by
      change qeFlatChartProfile m 1 d chartBase j.val read = profile at hProfile
      rw [← hAt, qeFlatChartProfile_at] at hProfile
      exact hProfile
    exact ⟨root.point g, (mem_sampleBlockPoints_iff_chartRoot g _).mpr ⟨root, rfl⟩,
      (hTruth _).mp (hEq ▸ hj.2), hEq.symm.trans hProfile'⟩
  · rintro ⟨x, hx, hHolds, hProfile⟩
    obtain ⟨root, rfl⟩ := (mem_sampleBlockPoints_iff_chartRoot g x).mp hx
    obtain ⟨r, hUse, _, hRow⟩ := samplingRecoveredUsable_complete g he hG charts hRead root
    let i := samplingTruthFoldRowIndex root.1 r
    have hEq := hRow.trans (hSign (root.point g))
    let j := i.castLE hCount
    refine ⟨j, ?_, ?_⟩
    · change flag i.val = true
      rw [hFlag, hUse, Bool.true_and, hEq]
      exact (hTruth _).mpr hHolds
    · change qeFlatChartProfile m 1 d chartBase i.val read = profile
      rw [qeFlatChartProfile_at]
      exact hEq.trans hProfile

end RelativizedClasses
