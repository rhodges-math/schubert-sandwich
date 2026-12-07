import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.RecoveryProjection
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Chart.Read
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.Default

/-! # Recover the chart count and root rows from any projected polynomial family -/

namespace PolynomialSystems

open RelativizedClasses MvPolynomial Polynomial

private abbrev countWordBit (q count : ℕ) (bit : Fin (2 ^ q)) : Bool :=
  modularBit (W := 2 ^ q) (count : ZMod (2 ^ (2 ^ q))) bit

private theorem augmentedProjectedChart_realSparseWords {w m n b d q t : ℕ}
    (e : Fin w ≃ Fin n ⊕ Fin b) (g : Fin m → MvPolynomial (Fin w) ℤ) (base : Fin b → ℝ)
    (source : LayerSchedule) (input : Fin source.literalCount → Bool) (rowStart : ℕ)
    (hRead : ∀ bit : Fin (1 + 2 * ((samplingProjectionOrdinal m n d).size + (sparseProjectionOrdinal
      m n d).size)),
      source.contents input source.depth (rowStart + bit.val) =
        qeRetainedRowBits (samplingAugmentedProjectedSigns e g d base) bit)
    (s : SamplingShape m n d) (j : Fin (2 ^ t)) (bit : Fin (2 ^ q)) :
    let G := fun j => splitBlockPolynomial e (g j)
    let real := samplingSpecialize G base
    let chart := ((samplingShapeOrdinal m n d).index s).val
    let tests := fun i : Fin (sparseProjectionTestCount m n d) =>
      samplingRootTestPolynomial real s ((samplingSparseTestOrdinal m n d).index.symm i)
    let F := augmentedSturmChartWordFrame source m n d q t rowStart chart
    F.contents input F.depth (0 + (j.val * 2 ^ q + bit.val)) =
      modularBit (sturmSparseMomentWords (D := sampleFactorBound n d) (RingHom.id ℝ)
        (sampleParameterPolynomial real s) tests q t j) bit := by
  intro G real chart tests F
  let ord := samplingSparseTestOrdinal m n d
  let f := samplingBaseEval base
  let srcTests : Fin (sparseProjectionTestCount m n d) → _ :=
    fun j => samplingRootTestPolynomial G s (ord.index.symm j)
  have hp : (sampleParameterPolynomial G s).map f = sampleParameterPolynomial real s :=
    map_sampleParameterPolynomial f G s
  have ht : (fun j => (srcTests j).map f) = tests :=
    funext (fun j => map_samplingRootTestPolynomial f G s (ord.index.symm j))
  rw [← hp, ← ht, sturmSparseMomentWords_specialized, Nat.zero_add]
  exact augmentedProjectedChart_sparseWords e g base source input rowStart hRead s j bit

/-- The default chart's count word and its packed derivative-first root rows. -/
def SamplingChartRecovery {m n d : ℕ} (real : Fin m → MvPolynomial (Fin n) ℝ)
    (s : SamplingShape m n d) (source : LayerSchedule) (input : Fin source.literalCount → Bool)
    (rowStart : ℕ) : Prop :=
  let chart := ((samplingShapeOrdinal m n d).index s).val
  let q := recoveryChartWordExponent n d
  let slots := recoveryChartSlots n d
  let out := recoveryAugmentedChart source m n d rowStart chart
  (∀ bit : Fin (2 ^ q), out.contents input out.depth bit.val =
    countWordBit q (sampleParameterPolynomial real s).roots.toFinset.card bit) ∧
  SamplingRecoveredRows real s slots (fun i => out.contents input out.depth (2 ^ q + i))

/-- The input of the packed recovery consists of the exact sparse moment words. -/
private def SamplingChartMoments {m n d : ℕ} (real : Fin m → MvPolynomial (Fin n) ℝ)
    (s : SamplingShape m n d) (source : LayerSchedule) (input : Fin source.literalCount → Bool)
    (rowStart : ℕ) : Prop :=
  let chart := ((samplingShapeOrdinal m n d).index s).val
  let q := recoveryChartWordExponent n d
  let t := augmentedSturmChartQueryExponent m n d
  let F := augmentedSturmChartWordFrame source m n d q t rowStart chart
  let tests := fun j : Fin (sparseProjectionTestCount m n d) =>
    samplingRootTestPolynomial real s ((samplingSparseTestOrdinal m n d).index.symm j)
  ∀ (j : Fin (2 ^ t)) (bit : Fin (2 ^ q)),
    F.contents input F.depth (0 + (j.val * 2 ^ q + bit.val)) =
      modularBit (sturmSparseMomentWords (D := sampleFactorBound n d) (RingHom.id ℝ)
        (sampleParameterPolynomial real s) tests q t j) bit

private theorem recoveryChart_of_realSparseWords {m n d : ℕ}
    (real : Fin m → MvPolynomial (Fin n) ℝ) (s : SamplingShape m n d)
    (source : LayerSchedule) (input : Fin source.literalCount → Bool) (rowStart : ℕ)
    (hWords : SamplingChartMoments real s source input rowStart) :
    SamplingChartRecovery real s source input rowStart := by
  unfold SamplingChartRecovery
  intro chart q slots _out
  let k := sparseProjectionTestCount m n d
  let D := sampleFactorBound n d
  let t := augmentedSturmChartQueryExponent m n d
  let c := (2 * k).size
  let levels := k.size
  let bound := recoveryChartBound n d
  obtain ⟨hSquare, hBits, hGram⟩ := recoveryWordExponent_fits slots bound
  obtain ⟨hLeaf, hLeafBits⟩ := recoveryChartLeaf_fits n d
  have hSlots : D ≤ slots := le_max_right _ _
  have hPos : 0 < slots := (by decide : 0 < 3).trans_le (le_max_left _ _)
  have hBound : D ≤ 2 ^ bound :=
    hSlots.trans (Nat.size_le.mp (le_rfl : slots.size ≤ bound)).le
  exact sparseRecoveryChart_of_words real s source input rowStart
    (q := q) (t := t) (c := c) (levels := levels) (slots := slots) (bound := bound)
    (augmentedSturmChartQueryCount_le m n d) (Nat.size_le.mp (le_rfl : (2 * k).size ≤ c)).le
    (recoveryLeafDepth_reaches k) hSlots hPos hSquare hBits hGram hBound hLeaf hLeafBits hWords

/-- The final free-variable chart uses this theorem with one fiber and no base coordinates. -/
theorem recoveryAugmentedProjectedChart_spec {w m n b d : ℕ}
    (e : Fin w ≃ Fin n ⊕ Fin b) (g : Fin m → MvPolynomial (Fin w) ℤ) (base : Fin b → ℝ)
    (source : LayerSchedule) (input : Fin source.literalCount → Bool) (rowStart : ℕ)
    (hRead : ∀ bit : Fin (1 + 2 * ((samplingProjectionOrdinal m n d).size + (sparseProjectionOrdinal
      m n d).size)),
      source.contents input source.depth (rowStart + bit.val) =
        qeRetainedRowBits (samplingAugmentedProjectedSigns e g d base) bit)
    (s : SamplingShape m n d) :
    SamplingChartRecovery (samplingSpecialize (fun j => splitBlockPolynomial e (g j)) base)
      s source input rowStart := by
  let real := samplingSpecialize (fun j => splitBlockPolynomial e (g j)) base
  have hWords : SamplingChartMoments real s source input rowStart := by
    unfold SamplingChartMoments
    intro chart q t F tests j bit
    exact augmentedProjectedChart_realSparseWords (w := w) (m := m) (n := n) (b := b) (d := d)
      (q := q) (t := t) e g base source input rowStart hRead s j bit
  exact recoveryChart_of_realSparseWords (m := m) (n := n) (d := d) real s source input
    rowStart hWords

end PolynomialSystems
