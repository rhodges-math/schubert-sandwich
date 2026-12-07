import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.AugmentedGuardedTarskiDirectory
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Readout.AugmentedGuardedTarskiRead
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Construction.SparseMomentRows

/-! # Retain the prior sign and coefficient registers alongside the chart words -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Run the padded chart query bank and carry the original source registers through it. -/
def augmentedSturmChartWordFrame (S : LayerSchedule) (m n d q t rowStart chart : ℕ)
    : LayerSchedule :=
  sturmCarryFrame S (augmentedSturmChartWordBank (bitSource S.width) m n d q t rowStart chart)
    S.width AddressedGate.copy

/-- In the chart word frame an active query reads its raw bank word and padding reads zero. -/
theorem augmentedSturmChartWordFrame_read (S : LayerSchedule) (m n d q t rowStart chart : ℕ)
    (input : Fin S.literalCount → Bool) (query : Fin (2 ^ t)) (bit : Fin (2 ^ q)) :
    let V := bitSource S.width
    let args : Fin V.literalCount → Bool := fun j => S.contents input S.depth j.val
    let W := augmentedSturmChartWordBank V m n d q t rowStart chart
    let T := augmentedSturmChartWordFrame S m n d q t rowStart chart
    T.contents input T.depth (query.val * 2 ^ q + bit.val) =
      W.contents args W.depth (query.val * 2 ^ q + bit.val) := by
  intro V args W T
  let i : Fin W.resultCount := ⟨query.val * 2 ^ q + bit.val, block_address_lt query bit⟩
  exact (sturmCarryFrame_read S W S.width AddressedGate.copy input i).trans (W.eval_eq_contents
    args i)

/-- The chart word frame, including its retained source registers, has a polynomial-time
directory. -/
theorem augmentedSturmChartWordFrameDirectory {S : List Bool → LayerSchedule}
    (hS : LayerDirectory S)
    {m n d q t rowStart chart : List Bool → ℕ}
    (hm : DirectoryNat m) (hn : UnaryFn n) (hd : DirectoryNat d) (hq : UnaryFn q)
    (ht : UnaryFn t) (hBase : DirectoryNat rowStart) (hChart : DirectoryNat chart) :
    LayerDirectory (fun x => augmentedSturmChartWordFrame (S x) (m x) (n x) (d x)
      (q x) (t x) (rowStart x) (chart x)) :=
  hS.routeCarryAlong (augmentedSturmChartWordBankDirectory (LayerDirectory.source hS.width)
    hm hn hd hq ht hBase hChart) hS.width (fun _ _ hw => .copy hw) (fun _ _ hw => .copy hw)

end RelativizedClasses

namespace PolynomialSystems

open RelativizedClasses MvPolynomial Polynomial

variable {blocks : List RealBlock} {block : RealBlock}

/-- With the augmented block signs in their registers, each chart query word reads the exact modular
Tarski sum. -/
theorem BlockState.augmentedSturmChartWordFrame_tarskiRead (S : BlockState (blocks ++ [block]))
    (base : Fin (quantifiedVariableCount blocks + 1) → ℝ)
    {d : ℕ} (hd : 1 < d) (he : Even d)
    (hDegree : ∀ i, (S.polynomial i).totalDegree ≤ d - 1)
    (source : LayerSchedule) (input : Fin source.literalCount → Bool) (rowStart : ℕ)
    (hRead : ∀ bit : Fin (1 + 2 * (S.eliminateLastAugmented d hd he hDegree).tests),
      source.contents input source.depth (rowStart + bit.val) =
        qeRetainedRowBits ((S.eliminateLastAugmented d hd he hDegree).signVector base) bit)
    (s : SamplingShape S.tests block.2 d) {q t : ℕ}
    (hSize : augmentedSturmChartQueryCount S.tests block.2 d ≤ 2 ^ t)
    (query : Fin (augmentedSturmChartQueryCount S.tests block.2 d)) (bit : Fin (2 ^ q)) :
    let G := fun j => splitBlockPolynomial (prefixBlockEquiv blocks block) (S.polynomial j)
    let f := samplingBaseEval base
    let p := sampleParameterPolynomial G s
    let g := samplingRootSparsePolynomial G s query
    let chart := ((samplingShapeOrdinal S.tests block.2 d).index s).val
    let T := augmentedSturmChartWordFrame source S.tests block.2 d q t rowStart chart
    T.contents input T.depth (query.val * 2 ^ q + bit.val) =
      modularBit (determinantRealQuery (p.map f) (g.map f) : ZMod (2 ^ (2 ^ q))) bit := by
  intro G f p g chart T
  let V := bitSource source.width
  let args : Fin V.literalCount → Bool := fun j => source.contents input source.depth j.val
  have hOld : V.contents args V.depth = source.contents input source.depth :=
    sturmCopySource_contents source input
  refine (augmentedSturmChartWordFrame_read source S.tests block.2 d q t rowStart chart
    input (query.castLE hSize) bit).trans ?_
  exact S.augmentedSturmChartWordBank_tarskiRead base hd he hDegree V args rowStart
    (fun j => (congrFun hOld (rowStart + j.val)).trans (hRead j)) s hSize query bit

/-- Every position in the carried frame implements the padded sparse moment vector. -/
theorem BlockState.augmentedSturmChartWordFrame_sparseWords (S : BlockState (blocks ++ [block]))
    (base : Fin (quantifiedVariableCount blocks + 1) → ℝ)
    {d : ℕ} (hd : 1 < d) (he : Even d)
    (hDegree : ∀ i, (S.polynomial i).totalDegree ≤ d - 1)
    (source : LayerSchedule) (input : Fin source.literalCount → Bool) (rowStart : ℕ)
    (hRead : ∀ bit : Fin (1 + 2 * (S.eliminateLastAugmented d hd he hDegree).tests),
      source.contents input source.depth (rowStart + bit.val) =
        qeRetainedRowBits ((S.eliminateLastAugmented d hd he hDegree).signVector base) bit)
    (s : SamplingShape S.tests block.2 d) {q t : ℕ}
    (hSize : augmentedSturmChartQueryCount S.tests block.2 d ≤ 2 ^ t)
    (query : Fin (2 ^ t)) (bit : Fin (2 ^ q)) :
    let G := fun j => splitBlockPolynomial (prefixBlockEquiv blocks block) (S.polynomial j)
    let tests := fun i : Fin (sparseProjectionTestCount S.tests block.2 d) =>
      samplingRootTestPolynomial G s ((samplingSparseTestOrdinal S.tests block.2 d).index.symm i)
    let f := samplingBaseEval base
    let p := sampleParameterPolynomial G s
    let chart := ((samplingShapeOrdinal S.tests block.2 d).index s).val
    let T := augmentedSturmChartWordFrame source S.tests block.2 d q t rowStart chart
    T.contents input T.depth (query.val * 2 ^ q + bit.val) =
      modularBit (sturmSparseMomentWords (D := sampleFactorBound block.2 d) f p tests q t
        query) bit := by
  intro G tests f p chart T
  by_cases h : query.val < augmentedSturmChartQueryCount S.tests block.2 d
  · let j : Fin (augmentedSturmChartQueryCount S.tests block.2 d) := ⟨query.val, h⟩
    unfold sturmSparseMomentWords
    rw [dite_eq_left h]
    exact S.augmentedSturmChartWordFrame_tarskiRead base hd he hDegree source input rowStart
      hRead s hSize j bit
  · let V := bitSource source.width
    let args : Fin V.literalCount → Bool := fun j => source.contents input source.depth j.val
    refine (augmentedSturmChartWordFrame_read source S.tests block.2 d q t rowStart chart input
      query bit).trans
      ((augmentedSturmChartWordBank_read V S.tests block.2 d q t rowStart chart args query
        bit).trans ?_)
    rw [ite_eq_right h, sturmSparseMomentWords, dite_eq_right h]
    simp [modularBit]

end PolynomialSystems
