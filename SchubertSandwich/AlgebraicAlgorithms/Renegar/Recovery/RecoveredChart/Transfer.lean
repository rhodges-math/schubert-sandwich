import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.CircuitChart

/-! # A finite chart's row certificate only uses its declared packet -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

/-- Preserve recovered-row semantics under pointwise agreement on the entire chart packet. -/
theorem SamplingRecoveredRows.transfer {m n d capacity : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {s : SamplingShape m n d} {read write : ℕ → Bool}
    (hRead : SamplingRecoveredRows g s capacity read)
    (hCopy : ∀ i < capacity * samplingTruthFoldStride m n d, write i = read i) :
    SamplingRecoveredRows g s capacity write := by
  let stride := samplingTruthFoldStride m n d
  have hRow (row : Fin capacity) (bit : Fin stride) :
      write (row.val * stride + bit.val) = read (row.val * stride + bit.val) :=
    hCopy _ (block_address_lt row bit)
  have hFlag (row : Fin capacity) :
      samplingRecoveredRowActive m n d write row.val = samplingRecoveredRowActive m n d read
        row.val := by
    have hPos : 0 < stride := by unfold stride; exact Nat.succ_pos _
    change write (row.val * stride) = read (row.val * stride)
    exact hCopy _ (by simpa only [Nat.add_zero] using block_address_lt row (⟨0, hPos⟩ : Fin stride))
  have hSigns (row : Fin capacity) (x : ℝ) (h : SamplingRecoveredRootFlags g s x read row.val) :
      SamplingRecoveredRootFlags g s x write row.val := by
    intro test
    let i := (samplingSparseTestOrdinal m n d).index test
    have hj (tag : Fin 2) : 1 + 2 * i.val + tag.val < stride := by
      have hi := i.isLt
      have ht := tag.isLt
      change 1 + 2 * i.val + tag.val < 1 + 2 * (samplingSparseTestOrdinal m n d).size
      omega
    have hSign := h test
    unfold SturmProjectionSignAt
    exact ⟨(hRow row ⟨_, hj 0⟩).trans hSign.1, (hRow row ⟨_, hj 1⟩).trans hSign.2⟩
  constructor
  · intro row active
    obtain ⟨x, hx⟩ := hRead.sound row ((hFlag row).symm.trans active)
    exact ⟨x, hSigns row x.val hx⟩
  · intro x
    obtain ⟨row, hR, hS⟩ := hRead.complete x
    exact ⟨row, (hFlag row).trans hR, hSigns row x.val hS⟩

end RelativizedClasses
