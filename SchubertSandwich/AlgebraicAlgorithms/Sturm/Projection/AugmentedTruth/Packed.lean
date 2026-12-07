import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.Profile

/-! # The prior-state register row supplies the guards and every appended sign -/

namespace PolynomialSystems

open RelativizedClasses MvPolynomial Polynomial

variable {blocks : List RealBlock} {block : RealBlock}

/-- Read both physical flags from a realized full prior-state row. -/
theorem BlockState.sturmProjectionSignAt_signVector (S : BlockState blocks)
    (x : Fin (quantifiedVariableCount blocks + 1) → ℝ) (read : ℕ → Bool) (start : ℕ)
    (hRead : ∀ bit : Fin (1 + 2 * S.tests),
      read (start + bit.val) = qeRetainedRowBits (S.signVector x) bit)
    (i : Fin S.tests) : SturmProjectionSignAt read start i.val (S.signVector x i) := by
  have hTag (tag : Fin 2) :
      read (sturmProjectionSignAddress start i.val tag.val) =
        decide (S.signVector x i = if tag.val = 0 then .pos else .zero) := by
    have hBound : 1 + (2 * i.val + tag.val) < 1 + 2 * S.tests := by
      have hi := i.isLt
      have ht := tag.isLt
      omega
    let bit : Fin (1 + 2 * S.tests) := ⟨1 + (2 * i.val + tag.val), hBound⟩
    have h := (hRead bit).trans (qeRetainedRowBits_tag (S.signVector x) i tag)
    simpa only [bit, sturmProjectionSignAddress, Nat.add_assoc] using h
  exact ⟨hTag 0, hTag 1⟩

/-- All sparse Sturm circuit columns are present in the augmented row at their prescribed
offsets. -/
theorem BlockState.sturmProjectionSignAt_appended (S : BlockState (blocks ++ [block]))
    (base : Fin (quantifiedVariableCount blocks + 1) → ℝ)
    {d : ℕ} (hd : 1 < d) (he : Even d)
    (hDegree : ∀ i, (S.polynomial i).totalDegree ≤ d - 1)
    (read : ℕ → Bool) (start : ℕ)
    (hRead : ∀ bit : Fin (1 + 2 * (S.eliminateLastAugmented d hd he hDegree).tests),
      read (start + bit.val) =
        qeRetainedRowBits ((S.eliminateLastAugmented d hd he hDegree).signVector base) bit)
    (s : SamplingShape S.tests block.2 d)
    (query : Fin (sparseSturmQueryCount (sparseProjectionTestCount S.tests block.2 d)
      (sampleFactorBound block.2 d))) (site : SturmProjectionSite (2 ^ samplingTarskiAddressExponent
        block.2 d)) :
    let G := fun j => splitBlockPolynomial (prefixBlockEquiv blocks block) (S.polynomial j)
    SturmProjectionSignAt read start (samplingAugmentedSturmIndex s query site).val
      (SignType.sign (samplingBaseEval base
        (sturmProjectionColumn (sampleParameterPolynomial G s) (samplingRootSparsePolynomial G s
          query) site))) := by
  intro G
  have h := (S.eliminateLastAugmented d hd he hDegree).sturmProjectionSignAt_signVector base
    read start hRead (samplingAugmentedSturmIndex s query site)
  rw [S.eliminateLastAugmented_signVector_sturm base hd he hDegree s query site] at h
  exact h

end PolynomialSystems
