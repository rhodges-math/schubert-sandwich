import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.AcceptedPayloadRoute
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.AcceptedProfiles
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Truth.QuantifiedProfileFlags
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.AcceptedOutput

/-! # Compact accepted free-variable profiles and write the output word -/

namespace RelativizedClasses

open Complexity PolynomialSystems MvPolynomial

/-- Local recovery supplies both test flags in the corresponding flat usable row. -/
theorem qeFlatChartProfile_flags_at {m n d capacity : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {s : SamplingShape m n d} {read : ℕ → Bool}
    (chartBase : ℕ)
    (h : SamplingRecoveredRows g s capacity (samplingTruthFoldChartRead capacity chartBase read s))
    (r : Fin capacity)
    (hUse : samplingRecoveredRowUsable m n d (samplingTruthFoldChartRead capacity chartBase read
      s) r.val = true)
    (i : Fin m) :
    let row := (samplingTruthFoldRowIndex s r).val
    SturmProjectionSignAt read (chartBase + row * samplingTruthFoldStride m n d)
      (sampleFactorBound n d + 3 + i.val) (qeFlatChartProfile m n d chartBase row read i) := by
  intro row
  let shifted (j : ℕ) := read (chartBase + j)
  have hShift : samplingTruthFoldChartRead capacity 0 shifted s =
      samplingTruthFoldChartRead capacity chartBase read s := by
    funext j
    simp only [samplingTruthFoldChartRead, shifted, Nat.zero_add, Nat.add_assoc]
  have hLocal : SamplingRecoveredRows g s capacity (samplingTruthFoldChartRead capacity 0
    shifted s) := by
    rw [hShift]
    exact h
  have hu : samplingRecoveredRowUsable m n d (samplingTruthFoldChartRead capacity 0 shifted s) r.val
    = true := by
    rw [hShift]
    exact hUse
  have hf := hLocal.inputFlags r hu i
  rw [hShift] at hf
  change SturmProjectionSignAt read (chartBase + (samplingTruthFoldRowIndex s r).val *
    samplingTruthFoldStride m n d)
    (sampleFactorBound n d + 3 + i.val) (qeFlatChartProfile m n d chartBase
      (samplingTruthFoldRowIndex s r).val read i)
  rw [qeFlatChartProfile_at]
  simpa only [SturmProjectionSignAt, sturmProjectionSignAddress, shifted, Nat.zero_add,
    Nat.add_assoc] using hf

/-- An accepting flag is set only at a usable recovered row, so its entire payload is exact. -/
theorem qeFreeAcceptedPayload_read {source : LayerSchedule} {tests d capacity rowExponent
    chartBase : ℕ}
    (input : Fin source.literalCount → Bool) (g : Fin tests → MvPolynomial (Fin 1) ℝ)
      (flag : ℕ → Bool)
    (hRows : ∀ s : SamplingShape tests 1 d, SamplingRecoveredRows g s capacity
      (samplingTruthFoldChartRead capacity chartBase (source.contents input source.depth) s))
    (hUse : ∀ (s : SamplingShape tests 1 d) (r : Fin capacity),
      flag (samplingTruthFoldRowIndex s r).val = true →
      samplingRecoveredRowUsable tests 1 d
        (samplingTruthFoldChartRead capacity chartBase (source.contents input source.depth)
          s) r.val = true)
    (hPad : ∀ i, samplingTruthFoldRowCount tests 1 d capacity ≤ i → flag i = false)
    (i : Fin (2 ^ rowExponent)) (j : Fin (1 + 2 * tests)) (hi : flag i.val = true) :
    let read := source.contents input source.depth
    (qeFreeAcceptedPayloadGate tests 1 d chartBase (i.val * (1 + 2 * tests) + j.val)).eval read =
      qeRetainedRowBits (qeFlatChartProfile tests 1 d chartBase i.val read) j := by
  intro read
  have hReal : i.val < samplingTruthFoldRowCount tests 1 d capacity := by
    by_contra! hn
    rw [hPad i.val hn] at hi
    cases hi
  let ix : Fin (samplingTruthFoldRowCount tests 1 d capacity) := ⟨i.val, hReal⟩
  obtain ⟨s, r, hAt⟩ := samplingTruthFoldRowIndex_surjective ix
  have hIndex : (samplingTruthFoldRowIndex s r).val = i.val := congrArg Fin.val hAt
  have hu : flag (samplingTruthFoldRowIndex s r).val = true := hIndex.symm ▸ hi
  apply qeFreeAcceptedPayloadGate_read source tests 1 d chartBase input i j
  intro k
  exact hIndex ▸ qeFlatChartProfile_flags_at chartBase (hRows s) r (hUse s r hu) k

/-- The free-variable port uses the chart's accepted profiles in stable order. -/
abbrev qeFreeAcceptedOutput (source : LayerSchedule) (q rowExponent m D d factor inputWidth
    chartBase : ℕ)
    (polynomials flags : ℕ → AddressedGate) : LayerSchedule :=
  qeAcceptedOutput source q rowExponent m D factor inputWidth polynomials flags
    (qeFreeAcceptedPayloadGate (m * (D + 1)) 1 d chartBase)

/-- Compose the accepted profile router, stable compactor and integer coefficient encoder. -/
theorem qeFreeAcceptedOutput_directory {source : List Bool → LayerSchedule} (hs : LayerDirectory
    source)
    {q rowExponent m D d factor inputWidth chartBase : List Bool → ℕ}
    (hq : UnaryFn q) (hr : UnaryFn rowExponent) (hm : DirectoryNat m) (hD : DirectoryNat D)
    (hd : DirectoryNat d) (hf : DirectoryNat factor) (hi : DirectoryNat inputWidth)
      (hb : DirectoryNat chartBase)
    {polynomials flags : List Bool → ℕ → AddressedGate}
    (hPoly : DirectoryRouter fun x _ wire => polynomials x wire)
    (hFlags : DirectoryRouter fun x _ wire => flags x wire) :
    LayerDirectory (fun x => qeFreeAcceptedOutput (source x) (q x) (rowExponent x)
      (m x) (D x) (d x) (factor x) (inputWidth x) (chartBase x) (polynomials x) (flags x)) :=
  qeAcceptedOutput_directory hs hq hr hm hD hf hi hPoly hFlags
    (qeFreeAcceptedPayloadGate_directory (hm.mul (hD.add (.constant 1))) (.const 1) hd hb)

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The exact profile read and ordinary output checks yield the padded word. -/
theorem qeFreeAcceptedOutput_eval {source : LayerSchedule}
    {q rowExponent m D d factor inputWidth chartBase capacity : ℕ}
    {polynomials flags : ℕ → AddressedGate} (input : Fin source.literalCount → Bool)
    (p : Fin m → Polynomial ℤ) (g : Fin (m * (D + 1)) → MvPolynomial (Fin 1) ℝ) (flag : ℕ → Bool)
    (hPoly : ∀ (i : Fin m) (j : Fin (2 ^ q * 2 ^ q)),
      (polynomials (i.val * (2 ^ q * 2 ^ q) + j.val)).eval (source.contents input source.depth) =
        polynomialPrefixBits ((p i).map (Int.castRingHom (Word q))) j)
    (hFlags : ∀ i : Fin (2 ^ rowExponent), (flags i.val).eval (source.contents input source.depth)
      = flag i.val)
    (hRows : ∀ s : SamplingShape (m * (D + 1)) 1 d, SamplingRecoveredRows g s capacity
      (samplingTruthFoldChartRead capacity chartBase (source.contents input source.depth) s))
    (hUse : ∀ (s : SamplingShape (m * (D + 1)) 1 d) (r : Fin capacity),
      flag (samplingTruthFoldRowIndex s r).val = true →
      samplingRecoveredRowUsable (m * (D + 1)) 1 d
        (samplingTruthFoldChartRead capacity chartBase (source.contents input source.depth)
          s) r.val = true)
    (hPad : ∀ i, samplingTruthFoldRowCount (m * (D + 1)) 1 d capacity ≤ i → flag i = false)
    (hDegree : D + 1 ≤ 2 ^ q) (hp : ∀ i, (p i).natDegree ≤ D)
    (hFit : ∀ (a : Fin (m * (D + 1))) (i : ℕ),
      signedWordFits (2 ^ q) ((indexedDerivativeTest p D a).coeff i)) :
    let items := qeFreeSignCandidates rowExponent (m * (D + 1)) d chartBase (source.contents input
      source.depth) flag
    List.ofFn ((qeFreeAcceptedOutput source q rowExponent m D d factor inputWidth chartBase
      polynomials flags).circuit.eval input) =
      (indexedSignDNF (indexedDerivativeTest p D) (qeAcceptedRows items)).outputWord factor
        inputWidth := by
  intro items
  exact qeAcceptedOutput_eval (source := source)
    (payload := qeFreeAcceptedPayloadGate (m * (D + 1)) 1 d chartBase)
    input p items hPoly hFlags (qeFreeAcceptedPayload_read (source := source) input g flag
      hRows hUse hPad)
    hDegree hp hFit

end RelativizedClasses
