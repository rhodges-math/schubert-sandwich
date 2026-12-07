import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.Trim

/-! # A realized padded tensor table feeds the chart truth fold in derivative order -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial Polynomial

/-- The formatted table returns the distinct-root count and the exact recovered rows after
discarding padded sign coordinates. -/
theorem recoveryChartOutput_of_padded {m n d k q slots : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {s : SamplingShape m n d}
    (hTests : (samplingSparseTestOrdinal m n d).size ≤ k)
    (T : CompressedSignTable (fun x : (sampleParameterPolynomial g s).roots.toFinset =>
      recoveryLocalSign (k := k) 0 (fun j => samplingRecoveredRootSigns g s x.val
        ((samplingSparseTestOrdinal m n d).index.symm j))))
    (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (hSlots : sampleFactorBound n d ≤ slots) (hCap : slots ≤ 2 ^ q) (hWidth : slots * (k * 2
      + 1) ≤ S.width)
    (h : RecoveryChildPacked (S.contents input S.depth) 0 slots T.pattern T.query) :
    let out := recoveryChartOutput S q slots (samplingSparseTestOrdinal m n d).size (k * 2 + 1) 0
    (∀ bit : Fin (2 ^ q), out.contents input out.depth bit.val =
      modularBit ((sampleParameterPolynomial g s).roots.toFinset.card : ZMod (2 ^ (2 ^ q))) bit) ∧
    SamplingRecoveredRows g s slots (fun i => out.contents input out.depth (2 ^ q + i)) := by
  intro out
  let table := recoveryTrimTable hTests T
  have hStride : 1 + 2 * (samplingSparseTestOrdinal m n d).size ≤ k * 2 + 1 := by omega
  apply recoveryChartOutput_spec table input ((samplingCompressedChartSize_le table).trans
    hSlots) hCap
    (by simpa only [Nat.zero_add] using hWidth) hStride
  intro row bit
  let b := bit.castLE hStride
  have hRow := h.pattern row b
  change S.contents input S.depth (0 + row.val * (k * 2 + 1) + bit.val) =
      if hRow : row.val < T.size then
        qeRetainedRowBits (table.pattern ⟨row.val, hRow⟩) bit else false
  refine hRow.trans ?_
  by_cases hr : row.val < T.size
  · rw [dite_eq_left hr, dite_eq_left hr]
    exact recoveryTrimTable_pattern_bits hTests T ⟨row.val, hr⟩ bit
  · rw [dite_eq_right hr, dite_eq_right hr]

end RelativizedClasses
