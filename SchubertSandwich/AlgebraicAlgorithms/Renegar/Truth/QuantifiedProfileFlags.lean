import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.CircuitChart
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.Fold

/-! # The child router reads the positive and zero flags of the affine input tests -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

/-- On an occupied usable row, both bits agree with the sign passed to the child state. -/
theorem SamplingRecoveredRows.inputFlags {m n d capacity : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {s : SamplingShape m n d} {read : ℕ → Bool}
    (h : SamplingRecoveredRows g s capacity (samplingTruthFoldChartRead capacity 0 read s))
    (row : Fin capacity)
    (hUse : samplingRecoveredRowUsable m n d (samplingTruthFoldChartRead capacity 0 read s)
      row.val = true)
    (i : Fin m) :
    SturmProjectionSignAt read (0 + (samplingTruthFoldRowIndex s row).val * samplingTruthFoldStride
      m n d)
      (sampleFactorBound n d + 3 + i.val)
      (samplingRecoveredInputProfile m n d (samplingTruthFoldChartRead capacity 0 read s)
        row.val i) := by
  let localRead := samplingTruthFoldChartRead capacity 0 read s
  have hActive : samplingRecoveredRowActive m n d localRead row.val = true :=
    (Bool.and_eq_true_iff.mp hUse).1
  obtain ⟨x, hx⟩ := h.sound row hActive
  let target : SamplingRootTest m n d := .inr (some (some i))
  have hCol : ((samplingSparseTestOrdinal m n d).index target).val = sampleFactorBound n d +
    3 + i.val := by
    change (sampleFactorBound n d + 1) + ((samplingTargetOrdinal m).index (some (some i))).val = _
    rw [samplingTargetOrdinal_atom]
    omega
  have hSign := hx.sign target
  change samplingRecoveredInputProfile m n d localRead row.val i = samplingRecoveredRootSigns g s
    x.val target at hSign
  have hFlag := hx target
  rw [← hSign, hCol] at hFlag
  simpa only [SturmProjectionSignAt, sturmProjectionSignAddress, samplingTruthFoldRowIndex,
    samplingTruthFoldChartRead, samplingRecoveredRowStart, samplingTruthFoldStride,
    Nat.zero_add, Nat.add_mul, Nat.add_assoc, localRead] using hFlag

end RelativizedClasses
