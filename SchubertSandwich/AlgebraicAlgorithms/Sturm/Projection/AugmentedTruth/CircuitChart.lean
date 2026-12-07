import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.Circuit
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.Fold
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.ShapeDirectory

/-! # The flat physical fold agrees with the verified named-chart fold -/

namespace RelativizedClasses

open PolynomialSystems

variable {m n d capacity : ℕ}

/-- The flat order keeps rows of one chart contiguous. -/
abbrev samplingTruthFoldRowCount (m n d capacity : ℕ) : ℕ :=
  (samplingShapeOrdinal m n d).size * capacity

/-- A row uses one activity bit and two bits for each sparse sign test. -/
abbrev samplingTruthFoldStride (m n d : ℕ) : ℕ :=
  1 + 2 * (samplingSparseTestOrdinal m n d).size

/-- The sign of the denominator follows the full derivative prefix and the ordinary derivative
test. -/
def samplingTruthFoldDenominatorBit (n d : ℕ) : ℕ :=
  2 + 2 * ((sampleFactorBound n d + 1) + 1)

/-- Address a row by taking the ordinal of its chart times the chart capacity and adding the row
index. -/
def samplingTruthFoldRowIndex (s : SamplingShape m n d) (row : Fin capacity) :
    Fin (samplingTruthFoldRowCount m n d capacity) :=
  ⟨((samplingShapeOrdinal m n d).index s).val * capacity + row.val,
    block_address_lt ((samplingShapeOrdinal m n d).index s) row⟩

/-- Every valid flat fold index belongs to a chart and row. -/
theorem samplingTruthFoldRowIndex_surjective (i : Fin (samplingTruthFoldRowCount m n d capacity)) :
    ∃ (s : SamplingShape m n d) (row : Fin capacity), samplingTruthFoldRowIndex s row = i := by
  let O := (samplingShapeOrdinal m n d).index
  obtain ⟨s, r, h⟩ := exists_block_address i
  refine ⟨O.symm s, r, Fin.ext ?_⟩
  change (O (O.symm s)).val * capacity + r.val = i.val
  rw [O.apply_symm_apply]
  exact h.symm

/-- The physical bank at the chart's flat origin gives the chart-local read function. -/
def samplingTruthFoldChartRead (capacity rows : ℕ) (read : ℕ → Bool)
    (s : SamplingShape m n d) (localBit : ℕ) : Bool :=
  read (rows + (((samplingShapeOrdinal m n d).index s).val * capacity) *
    samplingTruthFoldStride m n d + localBit)

/-- At an addressed chart row, the slot flag requires a usable row and selects a true existential or
a false universal truth bit. -/
theorem samplingTruthFoldSlotFlag_at (read : ℕ → Bool) (rows truths : ℕ) (universal : Bool)
    (s : SamplingShape m n d) (row : Fin capacity) :
    chartTruthFoldSlotFlag read rows (samplingTruthFoldStride m n d)
        (samplingTruthFoldDenominatorBit n d) truths universal (samplingTruthFoldRowIndex s
          row).val =
      (samplingRecoveredRowUsable m n d (samplingTruthFoldChartRead capacity rows read s) row.val &&
        (if universal then !read (truths + (samplingTruthFoldRowIndex s row).val)
        else read (truths + (samplingTruthFoldRowIndex s row).val))) := by
  let target : SamplingRootTest m n d := .inr (some none)
  have hColumn : ((samplingSparseTestOrdinal m n d).index target).val =
      (sampleFactorBound n d + 1) + 1 := by
    change (sampleFactorBound n d + 1) + ((samplingTargetOrdinal m).index (some none)).val = _
    rw [samplingTargetOrdinal_denominator]
  have hZero :
      sturmProjectionSignAddress (samplingRecoveredRowStart m n d row.val)
        ((samplingSparseTestOrdinal m n d).index target).val 1 =
      samplingRecoveredRowStart m n d row.val + samplingTruthFoldDenominatorBit n d := by
    rw [hColumn, sturmProjectionSignAddress, samplingTruthFoldDenominatorBit]
    omega
  change ((read (rows + (samplingTruthFoldRowIndex s row).val * samplingTruthFoldStride m n d) &&
      !read ((rows + (samplingTruthFoldRowIndex s row).val * samplingTruthFoldStride m n d) +
        samplingTruthFoldDenominatorBit n d)) && _) = _
  dsimp only [samplingRecoveredRowUsable]
  change _ = ((samplingTruthFoldChartRead capacity rows read s (samplingRecoveredRowStart m
    n d row.val) &&
    !samplingTruthFoldChartRead capacity rows read s
      (sturmProjectionSignAddress (samplingRecoveredRowStart m n d row.val)
        ((samplingSparseTestOrdinal m n d).index target).val 1)) && _)
  rw [hZero]
  simp only [samplingTruthFoldRowIndex, samplingTruthFoldChartRead, samplingRecoveredRowStart,
    samplingTruthFoldStride, Nat.add_mul, Nat.add_assoc]

/-- The two truth polarities use the same packed positions and ignoring rule. -/
def samplingTruthFoldUniversal : RealQuantifier → Bool
  | .exists' => false
  | .forall' => true

/-- The physical output is the earlier verified fold on the same chart rows. -/
theorem samplingTruthFoldCircuit_eq_fold (source : LayerSchedule) {q : ℕ}
    (hSlots : samplingTruthFoldRowCount m n d capacity ≤ 2 ^ q)
    (rows truths : ℕ) (quantifier : RealQuantifier) (input : Fin source.literalCount → Bool)
    (truth : (Fin m → SignType) → Bool)
    (hTruth : ∀ (s : SamplingShape m n d) (row : Fin capacity),
      let read := source.contents input source.depth
      let localRead := samplingTruthFoldChartRead capacity rows read s
      samplingRecoveredRowUsable m n d localRead row.val = true →
        read (truths + (samplingTruthFoldRowIndex s row).val) =
          truth (samplingRecoveredInputProfile m n d localRead row.val)) :
    let read := source.contents input source.depth
    let C := chartTruthFoldCircuit source q (samplingTruthFoldRowCount m n d capacity) rows
      (samplingTruthFoldStride m n d) (samplingTruthFoldDenominatorBit n d) truths
      (samplingTruthFoldUniversal quantifier)
    C.contents input C.depth 0 =
      samplingRecoveredTruthFold (n := n) (d := d) quantifier
        (samplingTruthFoldChartRead capacity rows read) capacity truth := by
  intro read C
  let U := samplingTruthFoldUniversal quantifier
  let localRead := samplingTruthFoldChartRead (m := m) (n := n) (d := d) capacity rows read
  let usable := fun (s : SamplingShape m n d) (r : Fin capacity) =>
    samplingRecoveredRowUsable m n d (localRead s) r.val
  let value := fun (s : SamplingShape m n d) (r : Fin capacity) =>
    truth (samplingRecoveredInputProfile m n d (localRead s) r.val)
  let flag := chartTruthFoldSlotFlag read rows (samplingTruthFoldStride m n d)
    (samplingTruthFoldDenominatorBit n d) truths U
  have hAt (s : SamplingShape m n d) (r : Fin capacity) :
      flag (samplingTruthFoldRowIndex s r).val =
        (usable s r && (if U then !value s r else value s r)) := by
    change chartTruthFoldSlotFlag read rows (samplingTruthFoldStride m n d)
      (samplingTruthFoldDenominatorBit n d) truths U (samplingTruthFoldRowIndex s r).val = _
    rw [samplingTruthFoldSlotFlag_at]
    change (usable s r && _) = _
    cases hu : usable s r
    · rfl
    · have h := hTruth s r hu
      change read (truths + (samplingTruthFoldRowIndex s r).val) = value s r at h
      rw [h]
  have hExists :
      (∃ i : Fin (samplingTruthFoldRowCount m n d capacity), flag i.val = true) ↔
      ∃ (s : SamplingShape m n d) (r : Fin capacity), usable s r = true ∧
        (if U then !value s r else value s r) = true := by
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨s, r, rfl⟩ := samplingTruthFoldRowIndex_surjective i
      rw [hAt, Bool.and_eq_true] at hi
      exact ⟨s, r, hi⟩
    · rintro ⟨s, r, hr⟩
      refine ⟨samplingTruthFoldRowIndex s r, ?_⟩
      rw [hAt, Bool.and_eq_true]
      exact hr
  rw [chartTruthFoldCircuit_at source hSlots rows (samplingTruthFoldStride m n d)
    (samplingTruthFoldDenominatorBit n d) truths U input]
  apply Bool.eq_iff_iff.mpr
  rw [samplingRecoveredTruthFold_flags]
  cases quantifier
  · simpa [U, samplingTruthFoldUniversal, flag, usable, value, localRead] using hExists
  · change (!decide (∃ i : Fin (samplingTruthFoldRowCount m n d capacity), flag i.val
      = true)) = true ↔
      ∀ (s : SamplingShape m n d) (r : Fin capacity), usable s r = true → value s r = true
    rw [Bool.not_eq_true', decide_eq_false_iff_not, hExists]
    change (¬ ∃ (s : SamplingShape m n d) (r : Fin capacity), usable s r = true ∧ !value s r
      = true) ↔ _
    constructor
    · intro h s r hu
      by_contra hv
      have hn : (!value s r) = true := by
        rw [Bool.not_eq_true']
        exact Bool.eq_false_iff.mpr hv
      exact h ⟨s, r, hu, hn⟩
    · rintro h ⟨s, r, hu, hv⟩
      rw [h s r hu] at hv
      contradiction

end RelativizedClasses
