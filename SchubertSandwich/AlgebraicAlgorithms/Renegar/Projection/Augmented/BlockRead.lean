import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.BlockRouting
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.OriginalRead
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Augmented.SparseProjectionRead

/-! # The complete physical projection produces one exact augmented block state -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Wd (q : ℕ) := 2 ^ q * 2 ^ q

/-- The physical bank packs the original and sparse columns at their joint ordinals. -/
theorem augmentedProjectionBank_prefix {source : LayerSchedule} {q m n b d w t L B W base workspace
    clock slack : ℕ}
    (e : Fin w ≃ Fin n ⊕ Fin b) (g : Fin m → MvPolynomial (Fin w) ℤ)
    (hd : 1 < d) (hBound : ∀ i, (g i).totalDegree ≤ d - 1)
    (hDegree : ∀ i, (g i).totalDegree ≤ B)
    (hWeight : ∀ i, (intMagnitudeMeasure.mvCoefficients (Fin w)).weight (g i) ≤ 2 ^ W)
    (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hD : WithinExponent L d)
    (degrees : SamplingChartDegreeBounds n d B base) (word : SamplingChartWordBounds n b m
      d t L W base q)
    (gram : SamplingOriginalGramCapacity n b d t L B W base q)
    (hFlat : 2 ^ samplingTarskiAddressExponent n d + samplingSturmInputDegree n d B < base)
    (capacity : SturmColumnPrecisionBounds q base b (2 ^ samplingTarskiAddressExponent n d)
      (samplingSturmInputDegree n d B) (samplingSturmInputWeight t L W) slack)
    (input : Fin source.literalCount → Bool)
    (hRead : SamplingLiftCoefficientReader q (source.contents input source.depth)
      (fun i => radixPolynomial base (samplingFiberPolynomial e g i)))
    (j : Fin ((samplingProjectionOrdinal m n d).size + (sparseProjectionOrdinal m n d).size))
    (hOriginalDegree : ∀ i, (projectedBlockFamily e g d i).totalDegree < base) (bit : Fin (Wd q)) :
    let count := (samplingProjectionOrdinal m n d).size + (sparseProjectionOrdinal m n d).size
    let V := augmentedProjectionColumnWorker (bitSource source.width) q n b m d base t L W
    let T := augmentedBlockProjectionBank source q n b m d base t L W workspace clock
    (∀ i, i < max 1 count → (V i).width ≤ workspace) →
    (∀ i, i < max 1 count → (V i).depth ≤ clock) →
    T.contents input T.depth (j.val * Wd q + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base (augmentedProjectedFamily e g d j)) bit := by
  intro count V T hWidth hDepth
  let left := (samplingProjectionOrdinal m n d).size
  let F := bitSource source.width
  let args : Fin F.literalCount → Bool := fun i => source.contents input source.depth i.val
  have hRegisters : F.contents args 0 = source.contents input source.depth := by
    funext i
    by_cases h : i < source.width
    · exact bitSource_contents args ⟨i, h⟩
    · exact (contents_zero_outside F args 0 i h).trans
        (contents_zero_outside source input source.depth i h).symm
  have hInput : SamplingLiftCoefficientReader q (F.contents args 0)
      (fun i => radixPolynomial base (samplingFiberPolynomial e g i)) := hRegisters.symm ▸ hRead
  have hBank := projectionPrefixBank_read V input (fun _ => rfl)
    (fun i => augmentedColumnWorker_resultCount F q n b m d base t L W i.val)
    hWidth hDepth j bit
  change T.contents input T.depth _ = _ at hBank
  rw [hBank]
  change (V j.val).contents args (V j.val).depth bit.val =
    polynomialPrefixBits (radixWordPolynomial base (augmentedProjectedFamily e g d j)) bit
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [augmentedProjectedFamily, Fin.addCases_left]
    have hi : i.val < left := i.isLt
    have hChoice := augmentedColumn_read_original F q n b m d base t L W
      i.val hi args bit.val
    let a := (samplingProjectionOrdinal m n d).index.symm i
    have hOriginal := originalProjectionWorker_prefix (source := F) e g a.1 hd hBound
      hDegree hWeight hn hm hD degrees word gram args hInput a.2 (hOriginalDegree i) bit
    have hi' := congrArg Fin.val ((samplingProjectionOrdinal m n d).index.apply_symm_apply i)
    change (originalProjectionWorker F q n b m d base t L W
      ((samplingProjectionOrdinal m n d).index (a.1, a.2)).val).contents _ _ bit.val
        = _ at hOriginal
    rw [hi'] at hOriginal
    exact hChoice.trans hOriginal
  · rw [augmentedProjectedFamily, Fin.addCases_right]
    have hChoice := augmentedColumn_read_sparse F q n b m d base t L W
      (left + i.val) (Nat.le_add_right _ _) args bit.val
    have hSparse := sparseProjectionWorker_prefix (source := F) e g hd hBound hDegree hWeight
      hn hm hD degrees word hFlat capacity args hInput i bit
    dsimp only at hChoice hSparse
    rw [show left + i.val - (samplingProjectionOrdinal m n d).size = i.val from
      Nat.add_sub_cancel_left left i.val] at hChoice
    exact Eq.trans hChoice hSparse

end RelativizedClasses
