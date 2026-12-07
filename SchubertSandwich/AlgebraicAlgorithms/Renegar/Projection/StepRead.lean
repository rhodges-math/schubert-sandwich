import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.StepSchedule
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Augmented.BlockInputRead
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.BlockStateRead

/-! # Carry the exact state polynomial and literal reads through one projection -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Wd (q : ℕ) := 2 ^ q * 2 ^ q

/-- The step writes the coefficients of the augmented projected state and carries through the
retained input bits. -/
theorem renegarProjectionStep_reads {blocks : List RealBlock} {block : RealBlock}
    {source : LayerSchedule} {q d t L B W base workspace clock saved slack : ℕ}
    (S : BlockState (blocks ++ [block]))
    (hd : 1 < d) (he : Even d) (hBound : ∀ i, (S.polynomial i).totalDegree ≤ d - 1)
    (hDegree : ∀ i, (S.polynomial i).totalDegree ≤ B) (hWeight : S.FitsWeight W)
    (hn : block.2 + 2 ≤ t) (hm : WithinExponent L S.tests) (hD : WithinExponent L d)
    (degrees : SamplingChartDegreeBounds block.2 d B base)
    (word : SamplingChartWordBounds block.2 (quantifiedVariableCount blocks + 1) S.tests d
      t L W base q)
    (gram : SamplingOriginalGramCapacity block.2 (quantifiedVariableCount blocks + 1) d t L
      B W base q)
    (hFlat : 2 ^ samplingTarskiAddressExponent block.2 d + samplingSturmInputDegree block.2
      d B < base)
    (capacity : SturmColumnPrecisionBounds q base (quantifiedVariableCount blocks + 1)
      (2 ^ samplingTarskiAddressExponent block.2 d) (samplingSturmInputDegree block.2 d B)
      (samplingSturmInputWeight t L W) slack)
    (input : Fin source.literalCount → Bool)
    (hRead : SamplingLiftCoefficientReader q (source.contents input source.depth)
      (fun i => radixPolynomial base (S.polynomial i))) :
    let A := lastBlockCoefficientBank (bitSource source.width) q base
      (quantifiedVariableCount blocks) block.2 S.tests
    let Q := S.eliminateLastAugmented d hd he hBound
    let b := quantifiedVariableCount blocks + 1
    let V := augmentedProjectionColumnWorker (bitSource A.width) q block.2 b S.tests d base t L W
    let T := renegarProjectionStepSchedule source q base (quantifiedVariableCount blocks)
      block.2 S.tests d t L W workspace clock saved
    (∀ i, i < max 1 Q.tests → (V i).width ≤ workspace) →
    (∀ i, i < max 1 Q.tests → (V i).depth ≤ clock) →
    SamplingLiftCoefficientReader q (T.contents input T.depth) (fun i => radixPolynomial base
      (Q.polynomial i)) ∧
    ∀ j : Fin saved, T.contents input T.depth (Q.tests * Wd q + j.val) =
      source.contents input source.depth (S.tests * Wd q + j.val) := by
  intro A Q b V T hWidth hDepth
  let F := bitSource source.width
  let args : Fin F.literalCount → Bool := fun i => source.contents input source.depth i.val
  let U := augmentedBlockProjectionBank A q block.2 b S.tests d base t L W workspace clock
  have hRegisters : F.contents args 0 = source.contents input source.depth := by
    funext i
    by_cases h : i < source.width
    · exact bitSource_contents args ⟨i, h⟩
    · exact (contents_zero_outside F args 0 i h).trans
        (contents_zero_outside source input source.depth i h).symm
  have hInput : SamplingLiftCoefficientReader q (F.contents args 0)
      (fun i => radixPolynomial base (S.polynomial i)) := hRegisters.symm ▸ hRead
  have hSplit := lastBlockCoefficientBank_blockState (source := F) S degrees.radix word.chartWhole
    (fun i => (hDegree i).trans_lt degrees.atom) args hInput
  have hSize : Q.tests * Wd q ≤ U.width := U.resultCount_le
  obtain ⟨hPrefix, hSaved⟩ := qeProjectionFrame_read source U (Q.tests * Wd q)
    (S.tests * Wd q) saved input hSize
  refine ⟨?_, hSaved⟩
  intro i slot bit
  let term := polynomialPrefixAddress slot bit
  let addr : Fin (Q.tests * Wd q) := ⟨i.val * Wd q + term.val, block_address_lt i term⟩
  have hOriginal (j : Fin (samplingProjectionOrdinal S.tests block.2 d).size) :
      (projectedBlockFamily (prefixBlockEquiv blocks block) S.polynomial d j).totalDegree <
        base := by
    have h := S.eliminateLast_degree_le d hd he hBound B hDegree j
    exact h.trans_lt ((Nat.mul_le_mul_left _ (le_max_right _ _)).trans_lt gram.degree)
  have h := augmentedBlockProjectionBank_prefix (source := A) S hd he hBound hDegree
    hWeight hn hm hD
    degrees word gram hFlat capacity args hSplit i hOriginal term hWidth hDepth
  have hBits : T.contents input T.depth (i.val * Wd q + (slot.val * 2 ^ q + bit.val)) =
      polynomialPrefixBits (((radixPolynomial base) (Q.polynomial i)).map (Int.castRingHom (ZMod
        (2 ^ (2 ^ q)))))
        (polynomialPrefixAddress slot bit) := (hPrefix addr).trans h
  rw [polynomialPrefixBits_at, Polynomial.coeff_map] at hBits
  exact hBits

end RelativizedClasses
