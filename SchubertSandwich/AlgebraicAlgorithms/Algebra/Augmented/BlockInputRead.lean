import SchubertSandwich.AlgebraicAlgorithms.Renegar.Coefficients.LastBlockCoefficientBank
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.Capture
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Augmented.BlockState

/-! # Feed the next chart the same coefficient array in fiber-first order -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

/-- The numeric permutation interchanges the last quantified block and the preceding variables. -/
theorem lastBlockCoefficientBank_blockState {blocks : List RealBlock} {block : RealBlock}
    {source : LayerSchedule} {q base : ℕ} (S : BlockState (blocks ++ [block]))
    (hb : 1 < base) (hCap : base ^ (block.2 + (quantifiedVariableCount blocks + 1)) ≤ 2 ^ q)
    (hDegree : ∀ i, (S.polynomial i).totalDegree < base)
    (input : Fin source.literalCount → Bool)
    (hRead : SamplingLiftCoefficientReader q (source.contents input source.depth)
      (fun i => radixPolynomial base (S.polynomial i))) :
    let T := lastBlockCoefficientBank source q base (quantifiedVariableCount blocks) block.2 S.tests
    SamplingLiftCoefficientReader q (T.contents input T.depth)
      (fun i => radixPolynomial base (samplingFiberPolynomial (prefixBlockEquiv blocks block)
        S.polynomial i)) := by
  intro T
  let a := quantifiedVariableCount blocks
  let k := block.2
  let h := congrArg (· + 1) (quantifiedVariableCount_snoc blocks block)
  let p := fun i => rename (Fin.cast h) (S.polynomial i)
  have hp (i : Fin S.tests) : (p i).totalDegree < base :=
    (totalDegree_rename_le _ _).trans_lt (hDegree i)
  have hP (i : Fin S.tests) : radixPolynomial base (p i) = radixPolynomial base (S.polynomial i) :=
    radixPolynomial_rename_cast h base (S.polynomial i)
  have hRead' : SamplingLiftCoefficientReader q (source.contents input source.depth)
      (fun i => radixPolynomial base (p i)) := (funext hP).symm ▸ hRead
  have hs := lastBlockCoefficientBank_read hb hCap source input p hp hRead'
  have hOrder (i : Fin S.tests) :
      rename (lastBlockFiberOrder a k) (p i) = samplingFiberPolynomial (prefixBlockEquiv blocks
        block) S.polynomial i := by
    dsimp only [p]
    rw [rename_rename]
    rfl
  intro i slot bit
  have h := hs i slot bit
  change T.contents input T.depth _ =
    modularBit ((radixPolynomial base (rename (lastBlockFiberOrder a k) (p i))).coeff slot.val :
      ZMod (2 ^ (2 ^ q))) bit at h
  rw [hOrder i] at h
  exact h

end RelativizedClasses
