import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.Default
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Chart.Read

/-! # Exact count and truth-fold rows with all resource choices discharged -/

namespace PolynomialSystems

open RelativizedClasses MvPolynomial Polynomial

variable {blocks : List RealBlock} {block : RealBlock}

/-- With the default chart capacities, the output gives the exact distinct-root count and recovered
root rows. -/
theorem BlockState.recoveryAugmentedChart_spec (S : BlockState (blocks ++ [block]))
    (base : Fin (quantifiedVariableCount blocks + 1) → ℝ)
    {d : ℕ} (hd : 1 < d) (he : Even d)
    (hDegree : ∀ i, (S.polynomial i).totalDegree ≤ d - 1)
    (source : LayerSchedule) (input : Fin source.literalCount → Bool) (rowStart : ℕ)
    (hRead : ∀ bit : Fin (1 + 2 * (S.eliminateLastAugmented d hd he hDegree).tests),
      source.contents input source.depth (rowStart + bit.val) =
        qeRetainedRowBits ((S.eliminateLastAugmented d hd he hDegree).signVector base) bit)
    (s : SamplingShape S.tests block.2 d) :
    let G := fun j => splitBlockPolynomial (prefixBlockEquiv blocks block) (S.polynomial j)
    let g := samplingSpecialize G base
    let chart := ((samplingShapeOrdinal S.tests block.2 d).index s).val
    let q := recoveryChartWordExponent block.2 d
    let slots := recoveryChartSlots block.2 d
    let out := recoveryAugmentedChart source S.tests block.2 d rowStart chart
    (∀ bit : Fin (2 ^ q), out.contents input out.depth bit.val =
      modularBit ((sampleParameterPolynomial g s).roots.toFinset.card : ZMod (2 ^ (2 ^ q))) bit) ∧
    SamplingRecoveredRows g s slots (fun i => out.contents input out.depth (2 ^ q + i)) := by
  intro G g chart q slots out
  let m := sparseProjectionTestCount S.tests block.2 d
  let t := augmentedSturmChartQueryExponent S.tests block.2 d
  let c := (2 * m).size
  let levels := m.size
  let bound := recoveryChartBound block.2 d
  obtain ⟨hSquare, hBits, hGram⟩ := recoveryWordExponent_fits slots bound
  obtain ⟨hLeaf, hLeafBits⟩ := recoveryChartLeaf_fits block.2 d
  have hSlots : sampleFactorBound block.2 d ≤ slots := le_max_right _ _
  have hPos : 0 < slots := (by decide : 0 < 3).trans_le (le_max_left _ _)
  have hBound : sampleFactorBound block.2 d ≤ 2 ^ bound :=
    hSlots.trans (Nat.size_le.mp (le_rfl : slots.size ≤ bound)).le
  exact S.augmentedSparseRecoveryChart_spec base hd he hDegree source input rowStart hRead s
    (q := q) (t := t) (c := c) (levels := levels) (slots := slots) (bound := bound)
    (augmentedSturmChartQueryCount_le S.tests block.2 d) (Nat.size_le.mp (le_rfl : (2 * m).size
      ≤ c)).le
    (recoveryLeafDepth_reaches m) hSlots hPos hSquare hBits hGram hBound hLeaf hLeafBits

end PolynomialSystems
