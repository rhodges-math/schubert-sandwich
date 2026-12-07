import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.RecoveryCore

/-! # A packed augmented sign row supplies the chart count and exact truth-fold inputs -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

/-- Evaluating sparse moments after mapping all coefficients to the reals gives the same words as
specializing the original moments. -/
theorem sturmSparseMomentWords_specialized {K : Type*} [CommRing K] {m D : ℕ}
    (f : K →+* ℝ) (p : Polynomial K) (tests : Fin m → Polynomial K) (q t : ℕ)
    (j : Fin (2 ^ t)) :
    sturmSparseMomentWords (D := D) (RingHom.id ℝ) (p.map f)
      (fun i => (tests i).map f) q t j = sturmSparseMomentWords (D := D) f p tests q t j := by
  unfold sturmSparseMomentWords
  by_cases h : j.val < sparseSturmQueryCount m D
  · rw [dite_eq_left h, dite_eq_left h, Polynomial.map_id, Polynomial.map_id,
    sparseSturmPolynomial_map]
  · rw [dite_eq_right h, dite_eq_right h]

end RelativizedClasses

namespace PolynomialSystems

open RelativizedClasses MvPolynomial Polynomial

variable {blocks : List RealBlock} {block : RealBlock}

/-- The configured chart recovery reads the exact distinct-root count and recovered root rows from
the retained augmented sign vector. -/
theorem BlockState.augmentedSparseRecoveryChart_spec (S : BlockState (blocks ++ [block]))
    (base : Fin (quantifiedVariableCount blocks + 1) → ℝ)
    {d : ℕ} (hd : 1 < d) (he : Even d)
    (hDegree : ∀ i, (S.polynomial i).totalDegree ≤ d - 1)
    (source : LayerSchedule) (input : Fin source.literalCount → Bool) (rowStart : ℕ)
    (hRead : ∀ bit : Fin (1 + 2 * (S.eliminateLastAugmented d hd he hDegree).tests),
      source.contents input source.depth (rowStart + bit.val) =
        qeRetainedRowBits ((S.eliminateLastAugmented d hd he hDegree).signVector base) bit)
    (s : SamplingShape S.tests block.2 d) {q t c levels slots bound : ℕ}
    (hQueryCount : augmentedSturmChartQueryCount S.tests block.2 d ≤ 2 ^ t)
    (hExp : 2 * sparseProjectionTestCount S.tests block.2 d ≤ 2 ^ c)
    (hLevels : sparseProjectionTestCount S.tests block.2 d ≤ 2 ^ levels)
    (hSlots : sampleFactorBound block.2 d ≤ slots) (hPos : 0 < slots)
    (hSquare : slots * slots + 1 ≤ 2 ^ q)
    (hBits : (slots * slots + bound) * (slots * slots) + 1 < 2 ^ q)
    (hGram : (slots * slots + (slots * slots + 2 * 0) + 1) * (slots * slots) + 1 < 2 ^ q)
    (hBound : sampleFactorBound block.2 d ≤ 2 ^ bound)
    (hLeaf : 3 + 1 ≤ 2 ^ q) (hLeafBits : (3 + bound) * 3 + 1 < 2 ^ q) :
    let G := fun j => splitBlockPolynomial (prefixBlockEquiv blocks block) (S.polynomial j)
    let g := samplingSpecialize G base
    let chart := ((samplingShapeOrdinal S.tests block.2 d).index s).val
    let out := augmentedSparseRecoveryChart source S.tests block.2 d q t c levels slots
      rowStart chart
    (∀ bit : Fin (2 ^ q), out.contents input out.depth bit.val =
      modularBit ((sampleParameterPolynomial g s).roots.toFinset.card : ZMod (2 ^ (2 ^ q))) bit) ∧
    SamplingRecoveredRows g s slots (fun i => out.contents input out.depth (2 ^ q + i)) := by
  intro G g chart _out
  let m := sparseProjectionTestCount S.tests block.2 d
  let D := sampleFactorBound block.2 d
  let ord := samplingSparseTestOrdinal S.tests block.2 d
  let f := samplingBaseEval base
  let p := sampleParameterPolynomial g s
  let srcTests : Fin m → _ := fun j => samplingRootTestPolynomial G s (ord.index.symm j)
  let tests : Fin m → Polynomial ℝ := fun j => samplingRootTestPolynomial g s (ord.index.symm j)
  let F := augmentedSturmChartWordFrame source S.tests block.2 d q t rowStart chart
  have hp : (sampleParameterPolynomial G s).map f = p :=
    map_sampleParameterPolynomial f G s
  have ht : (fun j : Fin m => (srcTests j).map f) = tests :=
    funext (fun j => map_samplingRootTestPolynomial f G s (ord.index.symm j))
  have hWords (j : Fin (2 ^ t)) (bit : Fin (2 ^ q)) :
      F.contents input F.depth (0 + (j.val * 2 ^ q + bit.val)) =
        modularBit (sturmSparseMomentWords (D := D) (RingHom.id ℝ) p tests q t j) bit := by
    rw [← hp, ← ht, sturmSparseMomentWords_specialized, Nat.zero_add]
    exact S.augmentedSturmChartWordFrame_sparseWords base hd he hDegree source input rowStart hRead
      s hQueryCount j bit
  exact sparseRecoveryChart_of_words g s source input rowStart hQueryCount hExp hLevels
    hSlots hPos hSquare hBits hGram hBound hLeaf hLeafBits hWords

end PolynomialSystems
