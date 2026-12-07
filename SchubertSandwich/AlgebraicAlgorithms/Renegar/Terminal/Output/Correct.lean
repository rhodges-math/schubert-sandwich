import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.AcceptedPayload
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Output.CorrectRows
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.CapacityInterpolation
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.CapacityOutput
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.Default

/-! # The terminal derivative chart gives the exact output and the geometry-only bounds -/

namespace RelativizedClasses

open PolynomialSystems

/-- Count the bits of a full modular coefficient prefix in the free output bank. -/
abbrev qeFreeOutputWordWidth (q : ℕ) := 2 ^ q * 2 ^ q

/-- Bit read from the signed integer polynomial in its dense modular word. -/
noncomputable abbrev qeFreeOutputCoefficientBits (q : ℕ) (p : Polynomial ℤ)
    (j : Fin (qeFreeOutputWordWidth q)) : Bool :=
  polynomialPrefixBits (q := q) (p.map (Int.castRingHom (ZMod (2 ^ (2 ^ q))))) j

/-- The accepted row circuit encodes a bounded output formula equivalent to the terminal state. -/
theorem qeFreeAcceptedOutput_correct {source : LayerSchedule} {chartBase polynomialBase : ℕ}
    (limit stage : ℕ) (shape : RealQEShape) (within : stage ≤ limit)
    (S : BlockState []) (description : (renegarAugmentedParameters (limit + 1) shape
      stage).Describes S)
    (literal : ℕ → Bool)
    (truth : (Fin (S.tests * ((renegarAugmentedParameters (limit + 1) shape stage).degree + 1)) →
      SignType) → Bool)
    (hTruth : ∀ x, truth (indexedSignProfile
      (S.freeProjectionDerivatives (renegarAugmentedParameters (limit + 1) shape stage).degree)
        (x 0)) = true ↔
      S.truth x) :
    let p := renegarAugmentedParameters (limit + 1) shape stage
    let q := renegarSturmWordExponent (limit + 1) shape
    let d := p.evenDegree
    let factor := freeChartOutputFactor limit shape
    let m := S.tests * (p.degree + 1)
    let slots := recoveryChartSlots 1 d
    let count := samplingTruthFoldRowCount m 1 d slots
    let input (i : Fin source.literalCount) := literal i.val
    let read := source.contents input source.depth
    let _flag i := if i < 2 ^ q then read i else false
    let charts := fun s : SamplingShape m 1 d => samplingTruthFoldChartRead slots chartBase read s
    let T := qeFreeAcceptedOutput source q q S.tests p.degree d factor shape.coefficientWidth
      chartBase (fun i => .copy (polynomialBase + i)) AddressedGate.copy
    (∀ s, SamplingRecoveredRows (S.freeChartTests p.degree) s slots (charts s)) →
    (∀ s (r : Fin slots), read (samplingTruthFoldRowIndex s r).val =
      (samplingRecoveredRowUsable m 1 d (charts s) r.val &&
        truth (samplingRecoveredInputProfile m 1 d (charts s) r.val))) →
    (∀ i : Fin (2 ^ q), count ≤ i.val → read i.val = false) →
    (∀ (i : Fin S.tests) (j : Fin (qeFreeOutputWordWidth q)),
      read (polynomialBase + (i.val * qeFreeOutputWordWidth q + j.val)) =
        qeFreeOutputCoefficientBits q (freeCoordinatePolynomial (S.polynomial i)) j) →
    ∃ output : RealQEOutput,
      (∀ x, output.holds x ↔ S.truth (fun _ => x)) ∧
      RenegarOutputBounds output factor shape.coefficientWidth ∧
      List.ofFn (n := T.resultCount) (T.circuit.eval (fun i : Fin T.literalCount =>
        literal i.val)) =
        output.outputWord factor shape.coefficientWidth := by
  intro p q d factor m slots count input read flag charts T hRows hFlag hPad hPoly
  let items := qeFreeSignCandidates q m d chartBase read flag
  let rows := qeAcceptedRows items
  let output := indexedSignDNF (S.freeProjectionDerivatives p.degree) rows
  have hCount : count ≤ 2 ^ q := by
    have h := (renegarFreeChart_counts_fit_word limit stage shape within).1
    change freeChartRootRows (p.tests * (p.degree + 1)) d ≤ 2 ^ q at h
    have hTests : p.tests = S.tests := description.tests_eq
    rw [hTests] at h
    exact h
  have hPad' (i : ℕ) (h : count ≤ i) : flag i = false := by
    by_cases hi : i < 2 ^ q
    · exact (ite_eq_left hi).trans (hPad ⟨i, hi⟩ h)
    · exact ite_eq_right hi
  have hFlag' (s : SamplingShape m 1 d) (r : Fin slots) :
      flag (samplingTruthFoldRowIndex s r).val =
        (samplingRecoveredRowUsable m 1 d (charts s) r.val &&
          truth (samplingRecoveredInputProfile m 1 d (charts s) r.val)) :=
    (ite_eq_left ((samplingTruthFoldRowIndex s r).isLt.trans_le hCount)).trans (hFlag s r)
  have hUse (s : SamplingShape m 1 d) (r : Fin slots)
      (ok : flag (samplingTruthFoldRowIndex s r).val = true) :
      samplingRecoveredRowUsable m 1 d (charts s) r.val = true :=
    (Bool.and_eq_true_iff.mp ((hFlag' s r).symm.trans ok)).1
  have hD : p.degree ≤ d - 1 := p.degree_le_evenDegree_sub_one
  have hd : 1 < d := p.evenDegree_gt_one
  have he : Even d := p.evenDegree_even
  obtain ⟨hHolds, hRowsLen⟩ := qeFreeAcceptedOutput_rows S (D := p.degree) (d := d) (slots :=
    slots) (q := q)
    (chartBase := chartBase) description.degree_le hd he hD read flag truth hTruth hCount
      hRows hFlag' hPad'
  have hBounds : RenegarOutputBounds output factor shape.coefficientWidth :=
    S.freeChartOutput_bounds limit stage shape within description rows hRowsLen
  let polynomials := fun i : Fin S.tests => freeCoordinatePolynomial (S.polynomial i)
  have hCap := renegarFreeChart_capacity_describes limit stage shape within S description
  have hCoeffDegree (i : Fin S.tests) : (polynomials i).natDegree ≤ p.degree :=
    (natDegree_freeCoordinatePolynomial_le _).trans (description.degree_le i)
  have hCoeffFit (a : Fin m) (i : ℕ) : signedWordFits (2 ^ q) ((S.freeProjectionDerivatives
    p.degree a).coeff i) :=
    S.freeChartDerivative_signedFits description.degree_le description.weight hCap a i
  refine ⟨output, hHolds, hBounds, ?_⟩
  exact qeFreeAcceptedOutput_eval (source := source) (q := q) (rowExponent := q) (m := S.tests)
    (D := p.degree) (d := d) (factor := factor) (inputWidth := shape.coefficientWidth)
    (chartBase := chartBase) (capacity := slots)
    (polynomials := fun i => .copy (polynomialBase + i)) (flags := AddressedGate.copy)
    input polynomials (S.freeChartTests p.degree) flag
    hPoly (fun i => (ite_eq_left i.isLt).symm) hRows hUse hPad' hCap.derivativeDegree
    hCoeffDegree hCoeffFit

end RelativizedClasses
