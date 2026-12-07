import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Truth.Ports
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Output.Correct
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Frame

/-! # Complete the last chart from its recovered rows, coefficients and Boolean input -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev terminalProfileValue (previous : LayerSchedule) (m D : ℕ) {kept : ℕ}
    (metadata : Fin kept → Bool) (profile : Fin (m * (D + 1)) → SignType) : Bool :=
  previous.contents (fun i => qeTruthInputBit (fun j => profile (freeChartZeroDerivativeIndex D
    j)) metadata i.val)
    previous.depth 0

/-- The terminal predicate reads just the zero-order signs of the free derivative profile. -/
theorem BlockState.freeChart_truthOfProfile (S : BlockState []) (D : ℕ)
    (truth : (Fin S.tests → SignType) → Bool) (hTruth : S.SignTruth truth) :
    ∀ x, truth (fun i => indexedSignProfile (S.freeProjectionDerivatives D) (x 0)
      (freeChartZeroDerivativeIndex D i)) = true ↔ S.truth x := by
  intro x
  change Fin 1 → ℝ at x
  have hSign (i : Fin S.tests) : indexedSignProfile (S.freeProjectionDerivatives D) (x 0)
      (freeChartZeroDerivativeIndex D i) = S.signVector x i := by
    have h := S.freeChartTests_zeroDerivativeSign D x i
    have hEval := S.freeChartTests_eval D (freeChartZeroDerivativeIndex D i) x
    exact (congrArg SignType.sign hEval).symm.trans h
  have he := congrArg (fun profile => truth profile = true) (funext hSign)
  exact he.to_iff.trans (hTruth x)

private theorem terminalAcceptedPorts {R previous : LayerSchedule}
    {q m D d poly kept workspace clock : ℕ} (literal : ℕ → Bool)
    (g : Fin (m * (D + 1)) → MvPolynomial (Fin 1) ℝ) (p : Fin m → Polynomial ℤ)
    (metadata : Fin kept → Bool) (hLiteral : previous.literalCount = 1 + 2 * m + kept)
    (hResult : previous.resultCount = 1) :
    let tests := m * (D + 1)
    let metadataBase := poly + m * qeFreeOutputWordWidth q
    let slots := recoveryChartSlots 1 d
    let count := samplingTruthFoldRowCount tests 1 d slots
    let W i := qeFreeTruthChild (bitSource R.width) previous m D d metadataBase i kept
    let input (i : Fin R.literalCount) := literal i.val
    let read := R.contents input R.depth
    let U := qeFreeTruthRows R previous m D d metadataBase kept workspace clock
    let A := qeFreeAcceptance U q tests d
    let atOutput := A.contents (fun i : Fin A.literalCount => literal i.val) A.depth
    let base := 3 * 2 ^ q + count
    let charts := fun s : SamplingShape tests 1 d => samplingTruthFoldChartRead slots base
      atOutput s
    count ≤ 2 ^ q →
    (∀ s : SamplingShape tests 1 d, SamplingRecoveredRows g s slots
      (samplingTruthFoldChartRead slots 0 read s)) →
    (∀ i : Fin kept, read (metadataBase + i.val) = metadata i) →
    (∀ (i : Fin m) (j : Fin (qeFreeOutputWordWidth q)),
      read (poly + (i.val * qeFreeOutputWordWidth q + j.val)) = qeFreeOutputCoefficientBits q
        (p i) j) →
    (∀ i < max 1 count, (W i).width ≤ workspace ∧ (W i).depth ≤ clock) →
    (∀ s, SamplingRecoveredRows g s slots (charts s)) ∧
    (∀ s (r : Fin slots), atOutput (samplingTruthFoldRowIndex s r).val =
      (samplingRecoveredRowUsable tests 1 d (charts s) r.val &&
        terminalProfileValue previous m D metadata (samplingRecoveredInputProfile tests 1 d
          (charts s) r.val))) ∧
    (∀ i : Fin (2 ^ q), count ≤ i.val → atOutput i.val = false) ∧
    ∀ (i : Fin m) (j : Fin (qeFreeOutputWordWidth q)),
      atOutput (base + poly + (i.val * qeFreeOutputWordWidth q + j.val))
        = qeFreeOutputCoefficientBits q (p i) j := by
  intro tests metadataBase slots count W input read U A atOutput base charts hCount hRows
    hMeta hPoly hFits
  obtain ⟨hRows', hFlag', hPad, hKeep⟩ := qeFreeAcceptance_transfer (R := R) (previous := previous)
    (q := q) (m := m) (D := D) (d := d) (metadataBase := metadataBase)
    (workspace := workspace) (clock := clock) (g := g)
    input metadata hLiteral hResult hCount hRows hMeta hFits
  refine ⟨hRows', hFlag', hPad, fun i j => ?_⟩
  rw [Nat.add_assoc]
  exact (hKeep (poly + (i.val * qeFreeOutputWordWidth q + j.val))).trans (hPoly i j)

/-- Encode a bounded output from the exact free chart signs, coefficients and truth values. -/
theorem renegarTerminalTruthRead {R previous : LayerSchedule}
    (limit stage : ℕ) (shape : RealQEShape) (within : stage ≤ limit)
    (S : BlockState []) (description : (renegarAugmentedParameters (limit + 1) shape
      stage).Describes S)
    (literal : ℕ → Bool) {poly kept workspace clock : ℕ} (metadata : Fin kept → Bool)
    (hLiteral : previous.literalCount = 1 + 2 * S.tests + kept) (hResult : previous.resultCount = 1)
    (hTruth : S.SignTruth (fun signs =>
      previous.contents (fun i => qeTruthInputBit signs metadata i.val) previous.depth 0)) :
    let p := renegarAugmentedParameters (limit + 1) shape stage
    let q := renegarSturmWordExponent (limit + 1) shape
    let d := p.evenDegree
    let factor := freeChartOutputFactor limit shape
    let tests := S.tests * (p.degree + 1)
    let metadataBase := poly + S.tests * qeFreeOutputWordWidth q
    let slots := recoveryChartSlots 1 d
    let count := samplingTruthFoldRowCount tests 1 d slots
    let W i := qeFreeTruthChild (bitSource R.width) previous S.tests p.degree d metadataBase i kept
    let input (i : Fin R.literalCount) := literal i.val
    let read := R.contents input R.depth
    let F := qeFreeTerminalOutput R previous q S.tests p.degree d factor shape.coefficientWidth
      poly kept workspace clock
    (∀ s : SamplingShape tests 1 d, SamplingRecoveredRows (S.freeChartTests p.degree) s slots
      (samplingTruthFoldChartRead slots 0 read s)) →
    (∀ i : Fin kept, read (metadataBase + i.val) = metadata i) →
    (∀ (i : Fin S.tests) (j : Fin (qeFreeOutputWordWidth q)),
      read (poly + (i.val * qeFreeOutputWordWidth q + j.val)) =
        qeFreeOutputCoefficientBits q (freeCoordinatePolynomial (S.polynomial i)) j) →
    (∀ i < max 1 count, (W i).width ≤ workspace ∧ (W i).depth ≤ clock) →
    ∃ output : RealQEOutput,
      (∀ x, output.holds x ↔ S.truth (fun _ => x)) ∧
      RenegarOutputBounds output factor shape.coefficientWidth ∧
      List.ofFn (n := F.resultCount) (F.circuit.eval (fun i : Fin F.literalCount =>
        literal i.val)) =
        output.outputWord factor shape.coefficientWidth := by
  intro p q d factor tests metadataBase slots count W input read F hRows hMeta hPoly hFits
  let U := qeFreeTruthRows R previous S.tests p.degree d metadataBase kept workspace clock
  let A := qeFreeAcceptance U q tests d
  let base := 3 * 2 ^ q + count
  have hCount : count ≤ 2 ^ q := by
    have h := (renegarFreeChart_counts_fit_word limit stage shape within).1
    change freeChartRootRows (p.tests * (p.degree + 1)) d ≤ 2 ^ q at h
    have hTests : p.tests = S.tests := description.tests_eq
    rw [hTests] at h
    exact h
  obtain ⟨hRows', hFlag', hPad, hPoly'⟩ := terminalAcceptedPorts (R := R) (previous := previous)
    (q := q) (m := S.tests) (D := p.degree) (d := d) (poly := poly)
    (workspace := workspace) (clock := clock) literal (S.freeChartTests p.degree)
    (fun i => freeCoordinatePolynomial (S.polynomial i)) metadata hLiteral hResult
    hCount hRows hMeta hPoly hFits
  let readA := A.contents (fun i : Fin A.literalCount => literal i.val) A.depth
  let charts := fun s : SamplingShape tests 1 d => samplingTruthFoldChartRead slots base readA s
  let truth := terminalProfileValue previous S.tests p.degree metadata
  change ∀ s : SamplingShape tests 1 d, SamplingRecoveredRows (S.freeChartTests p.degree) s slots
    (charts s) at hRows'
  change ∀ s (r : Fin slots), readA (samplingTruthFoldRowIndex s r).val =
    (samplingRecoveredRowUsable tests 1 d (charts s) r.val &&
      truth (samplingRecoveredInputProfile tests 1 d (charts s) r.val)) at hFlag'
  change ∀ i : Fin (2 ^ q), count ≤ i.val → readA i.val = false at hPad
  change ∀ (i : Fin S.tests) (j : Fin (qeFreeOutputWordWidth q)),
    readA (base + poly + (i.val * qeFreeOutputWordWidth q + j.val)) =
      qeFreeOutputCoefficientBits q (freeCoordinatePolynomial (S.polynomial i)) j at hPoly'
  let C := qeFreeAcceptedOutput A q q S.tests p.degree d factor shape.coefficientWidth
    base (fun i => .copy (base + poly + i)) AddressedGate.copy
  have hFrame : F = C := by
    change qeFreeTerminalOutput R previous q S.tests p.degree d factor shape.coefficientWidth
      poly kept workspace clock = C
    simp only [qeFreeTerminalOutput, C, A, U, base, count, slots, tests, metadataBase,
      renegarTerminalChartOrigin, qeFreeOutputWordWidth]
  let encode (T : LayerSchedule) := List.ofFn (n := T.resultCount)
    (T.circuit.eval (fun i : Fin T.literalCount => literal i.val))
  have hWord : encode F = encode C := congrArg encode hFrame
  clear_value A
  dsimp only [q, readA] at hPoly'
  let original (signs : Fin S.tests → SignType) :=
    previous.contents (fun i => qeTruthInputBit signs metadata i.val) previous.depth 0
  have hOriginal : S.SignTruth original := hTruth
  have hSigns := BlockState.freeChart_truthOfProfile S p.degree original hOriginal
  obtain ⟨output, hMeaning, hBounds, hEval⟩ :=
    qeFreeAcceptedOutput_correct (source := A) (chartBase := base) (polynomialBase := base + poly)
    limit stage shape within S description literal truth hSigns hRows' hFlag' hPad hPoly'
  have hEncoded : encode C = output.outputWord factor shape.coefficientWidth := hEval
  refine ⟨output, hMeaning, hBounds, ?_⟩
  change encode F = output.outputWord factor shape.coefficientWidth
  exact hWord.trans hEncoded

end RelativizedClasses
