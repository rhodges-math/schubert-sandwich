import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Dispatch.Select
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.SplitRunRead

/-! # Exact padded coordinate lists from runtime degree words -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- A selected projection returns the exact length and a cap-sized padded fraction list. -/
def NeffProjectionDispatchReads (p : Polynomial ℤ) (q q₀ cap width precision : ℕ)
    (read : ℕ → Bool) : Prop :=
  ∃ values : List GaussianFraction,
    values.map (fun u => u.value.re) = neffIntegralRealRootList p width precision ∧
    values.length ≤ cap ∧ values.length < 2 ^ q ∧
    (∀ u ∈ values, u.imag = 0 ∧ NeffLeafFieldsFit q u ∧ NeffLeafMagnitudeFits q₀ u) ∧
    (∀ bit : Fin (2 ^ q), read bit.val = values.length.testBit bit.val) ∧
    ∀ (row : Fin cap) (bit : Fin (neffRealSplitRecordWidth q)),
      read (2 ^ q + (row.val * neffRealSplitRecordWidth q + bit.val)) =
        neffRealSplitRecordBit values[row.val]? bit

private theorem projectionLeaves_more_than_degree (degree normalized width precision : ℕ) :
    normalized < (neffProjectionArmShape degree normalized width precision).leafCount := by
  change normalized < 2 ^ (24 * (normalized.log2 + 1))
  by_cases h : normalized = 0
  · rw [h]
    exact Nat.two_pow_pos _
  · exact (Nat.log2_lt h).1 (by omega)

private theorem projectionRetain_read {p : Polynomial ℤ} {q q₀ degree normalized cap width
    precision : ℕ}
    {read selected : ℕ → Bool} (hn : normalized ≤ cap)
    (hSplit : NeffProjectionSplitRunReads p q q₀
      (neffProjectionArmShape degree normalized width precision).treeDepth normalized width
      precision read)
    (hSelected : ∀ bit : Fin (neffProjectionDispatchOutputWidth q cap),
      selected bit.val = if bit.val < 2 ^ q +
        (neffProjectionArmShape degree normalized width precision).leafCount *
          neffRealSplitRecordWidth q then read bit.val else false) :
    NeffProjectionDispatchReads p q q₀ cap width precision selected := by
  let s := neffProjectionArmShape degree normalized width precision
  obtain ⟨values, hValues, hLength, hWord, hFit, hCount, hRows⟩ := hSplit
  refine ⟨values, hValues, hLength.trans hn, hWord, hFit, ?_, ?_⟩
  · intro bit
    let i : Fin (neffProjectionDispatchOutputWidth q cap) := bit.castLE (Nat.le_add_right _ _)
    have hi : i.val < 2 ^ q + s.leafCount * neffRealSplitRecordWidth q :=
      bit.isLt.trans_le (Nat.le_add_right _ _)
    exact (hSelected i).trans ((ite_eq_left hi).trans (hCount bit))
  · intro row bit
    let W := neffRealSplitRecordWidth q
    let i : Fin (neffProjectionDispatchOutputWidth q cap) :=
      ⟨2 ^ q + (row.val * W + bit.val), Nat.add_lt_add_left (block_address_lt row bit) _⟩
    refine (hSelected i).trans ?_
    by_cases hr : row.val < s.leafCount
    · let j : Fin s.leafCount := ⟨row.val, hr⟩
      have hi : i.val < 2 ^ q + s.leafCount * W :=
        Nat.add_lt_add_left (block_address_lt j bit) _
      exact (ite_eq_left hi).trans (hRows j bit)
    · have hi : 2 ^ q + s.leafCount * W ≤ i.val := Nat.add_le_add_left
        ((Nat.mul_le_mul_right W (Nat.le_of_not_gt hr)).trans (Nat.le_add_right _ _)) _
      have hOut : values.length ≤ row.val := hLength.trans
        ((projectionLeaves_more_than_degree degree normalized width precision).le.trans
          (Nat.le_of_not_gt hr))
      rw [ite_eq_right (not_lt_of_ge hi), List.getElem?_eq_none hOut]
      rfl

/-- A verified split supplies one family for every genuine degree pair. The dispatcher accepts
runtime degree words and uses a single output layout for both coordinate projections. -/
theorem neffProjectionDispatch_verified (hSplit : NeffRealSplitSchedule) :
    ∃ (wordExponent : List Bool → ℕ) (family : List Bool → LayerSchedule) (constant power : ℕ),
      UnaryFn wordExponent ∧ LayerDirectory family ∧ 0 < constant ∧
      (∀ s : NeffRealSplitShape,
        let bound := constant * s.parameterSize ^ power
        wordExponent s.encode ≤ bound ∧ (family s.encode).depth ≤ bound ∧
          (family s.encode).width ≤ 2 ^ bound) ∧
      ∀ (source : LayerSchedule) (e q cap width precision workspace clock : ℕ)
        (ports : NeffProjectionPorts) (p : Polynomial ℤ), p ≠ 0 →
        (∀ j, |(p.coeff j : ℝ)| ≤ (2 : ℝ) ^ width) →
        ∀ input : Fin source.literalCount → Bool,
          let d := p.natDegree
          let n := (neffProjectionFactor p).natDegree
          let s := neffProjectionArmShape d n width precision
          let q₀ := wordExponent s.encode
          let D := neffProjectionDispatch source wordExponent family e q cap width precision
            workspace clock ports
          cap < 2 ^ e → cap < 2 ^ (2 ^ q) → d ≤ cap → n ≤ cap → q₀ ≤ q →
          NeffProjectionObservedDegrees q ports (source.contents input source.depth) d n →
          (∀ i : Fin (2 ^ (e + e)),
            (neffProjectionDispatchArm source.width wordExponent family e q cap width precision
              ports i.val).width ≤ workspace) →
          (∀ i : Fin (2 ^ (e + e)),
            (neffProjectionDispatchArm source.width wordExponent family e q cap width precision
              ports i.val).depth ≤ clock) →
          (∀ (i bit : Fin (2 ^ q₀)), source.contents input source.depth
            (ports.numerator + (i.val * ports.stride + bit.val)) =
              modularBit ((neffProjectionSplitNumerator p).coeff i.val : Word q₀) bit) →
          (∀ bit : Fin (2 ^ q₀), source.contents input source.depth (ports.denominator + bit.val) =
            modularBit (p.leadingCoeff.natAbs : Word q₀) bit) →
          NeffProjectionDispatchReads p q q₀ cap width precision (D.contents input D.depth) := by
  obtain ⟨expo, family, constant, power, hExpo, hFamily, hPos, hBounds, hRun⟩ :=
    neffProjectionSplitRun_verified hSplit
  refine ⟨expo, family, constant, power, hExpo, hFamily, hPos, hBounds, ?_⟩
  intro source e q cap width precision workspace clock ports p hp hHeight input
    d n s q₀ D hCode hCap hd hn hQ hObserved hWorkspace hClock hNum hDen
  let C := bitSource source.width
  let args : Fin C.literalCount → Bool := fun i => source.contents input source.depth i.val
  let A := neffProjectionSplitRun C expo family q d n width precision
    ports.numerator ports.stride ports.denominator
  have hCopy : C.contents args C.depth = source.contents input source.depth :=
    neffProjectionDispatch_sourceContents source input
  have hNum' (i bit : Fin (2 ^ q₀)) : C.contents args C.depth
      (ports.numerator + (i.val * ports.stride + bit.val)) =
        modularBit ((neffProjectionSplitNumerator p).coeff i.val : Word q₀) bit := by
    rw [hCopy]
    exact hNum i bit
  have hDen' (bit : Fin (2 ^ q₀)) : C.contents args C.depth (ports.denominator + bit.val) =
      modularBit (p.leadingCoeff.natAbs : Word q₀) bit := by
    rw [hCopy]
    exact hDen bit
  have hSplit : NeffProjectionSplitRunReads p q q₀ s.treeDepth n width precision
      (A.contents args A.depth) := hRun C q d n width precision ports.numerator ports.stride
        ports.denominator p hp rfl rfl hHeight args hQ hNum' hDen'
  exact projectionRetain_read hn hSplit fun bit =>
    neffProjectionDispatch_select source expo family ports input hCode hCap hd hn hObserved
      hWorkspace hClock bit

end RelativizedClasses
