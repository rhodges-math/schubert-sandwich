import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.BlockRead

/-! # The bank represents one quantified block update -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Wd (q : ℕ) := 2 ^ q * 2 ^ q

/-- With fitted bounds and exact input prefixes, the bank returns the radix-encoded polynomial of
every augmented block projection. -/
theorem augmentedBlockProjectionBank_prefix {blocks : List RealBlock} {block : RealBlock}
    {source : LayerSchedule} {q d t L B W base workspace clock slack : ℕ}
    (S : BlockState (blocks ++ [block]))
    (hd : 1 < d) (he : Even d) (hBound : ∀ i, (S.polynomial i).totalDegree ≤ d - 1)
    (hDegree : ∀ i, (S.polynomial i).totalDegree ≤ B) (hWeight : S.FitsWeight W)
    (hn : block.2 + 2 ≤ t) (hm : WithinExponent L S.tests) (hD : WithinExponent L d)
    (degrees : SamplingChartDegreeBounds block.2 d B base)
    (word : SamplingChartWordBounds block.2 (quantifiedVariableCount blocks + 1)
      S.tests d t L W base q)
    (gram : SamplingOriginalGramCapacity block.2 (quantifiedVariableCount blocks + 1) d t L
      B W base q)
    (hFlat : 2 ^ samplingTarskiAddressExponent block.2 d + samplingSturmInputDegree block.2
      d B < base)
    (capacity : SturmColumnPrecisionBounds q base (quantifiedVariableCount blocks + 1)
      (2 ^ samplingTarskiAddressExponent block.2 d) (samplingSturmInputDegree block.2 d B)
      (samplingSturmInputWeight t L W) slack)
    (input : Fin source.literalCount → Bool)
    (hRead : SamplingLiftCoefficientReader q (source.contents input source.depth)
      (fun i => radixPolynomial base (samplingFiberPolynomial (prefixBlockEquiv blocks block)
        S.polynomial i)))
    (j : Fin (S.eliminateLastAugmented d hd he hBound).tests)
    (hOriginalDegree : ∀ i, (projectedBlockFamily (prefixBlockEquiv blocks block) S.polynomial d
      i).totalDegree < base)
    (bit : Fin (Wd q)) :
    let b := quantifiedVariableCount blocks + 1
    let V := augmentedProjectionColumnWorker (bitSource source.width) q block.2 b S.tests d
      base t L W
    let T := augmentedBlockProjectionBank source q block.2 b S.tests d base t L W workspace clock
    (∀ i, i < max 1 (S.eliminateLastAugmented d hd he hBound).tests → (V i).width ≤ workspace) →
    (∀ i, i < max 1 (S.eliminateLastAugmented d hd he hBound).tests → (V i).depth ≤ clock) →
    T.contents input T.depth (j.val * Wd q + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base ((S.eliminateLastAugmented d hd he
        hBound).polynomial j)) bit := by
  intro b V T hWidth hDepth
  dsimp only [BlockState.eliminateLastAugmented, BlockState.appendTests, BlockState.eliminateLast]
    at j hWidth hDepth ⊢
  have h := augmentedProjectionBank_prefix (source := source) (q := q) (n := block.2) (b := b)
    (m := S.tests) (d := d) (workspace := workspace) (clock := clock)
    (prefixBlockEquiv blocks block) S.polynomial hd hBound hDegree hWeight hn hm hD degrees
      word gram
    hFlat capacity input hRead j hOriginalDegree bit hWidth hDepth
  simpa only [T, b, augmentedProjectedFamily] using h

end RelativizedClasses
