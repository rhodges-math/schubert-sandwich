import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Projection.FrameReadCoefficient
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Projection.SignsConstant

/-! # The empty-base sign profile together with the prior free-state frame -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Wd (q : ℕ) := 2 ^ q * 2 ^ q

private theorem qeFreeSignFrame_reads_of_capacity {source : LayerSchedule}
    {q D d t L W base workspace clock slack : ℕ} (S : BlockState [])
    (hStateDegree : ∀ i, (S.polynomial i).totalDegree ≤ D) (hCap : D ≤ d - 1) (hd : 1 < d)
    (hn : 3 ≤ t) (hm : WithinExponent L (S.tests * (D + 1))) (hD : WithinExponent L d)
    (hWeight : ∀ i, (intMagnitudeMeasure.mvCoefficients (Fin 1)).weight (S.freeChartIntegerTests
      D i) ≤ 2 ^ W)
    (caps : FreeChartCapacity (S.tests * (D + 1)) D d t L W base q slack)
    (gram : SamplingOriginalGramCapacity 1 0 d t L D W base q)
    (hFlat : 2 ^ samplingTarskiAddressExponent 1 d + samplingSturmInputDegree 1 d D < base)
    (hSigned : ∀ i, signedWordFits (2 ^ q)
      ((augmentedProjectedFamily freeChartSplitEquiv (S.freeChartIntegerTests D) d i).coeff 0))
    (input : Fin source.literalCount → Bool)
    (hRead : SamplingLiftCoefficientReader q (source.contents input source.depth)
      (fun i => radixPolynomial base (S.polynomial i))) :
    let tests := S.tests * (D + 1)
    let count := qeFreeProjectionCount tests d
    let A := qeFreeChartInputSchedule source q S.tests D AddressedGate.copy
    let V := augmentedProjectionColumnWorker (bitSource A.width) q 1 0 tests d base t L W
    let F := qeFreeProjectedSignFrame source q S.tests D d base t L W workspace clock
    (∀ i, i < max 1 count → (V i).width ≤ workspace) →
    (∀ i, i < max 1 count → (V i).depth ≤ clock) →
    (∀ j : Fin (1 + 2 * count),
      F.contents input F.depth j.val =
        qeRetainedRowBits (fun i => SignType.sign (samplingBaseEval (fun x : Fin 0 => x.elim0)
          (augmentedProjectedFamily freeChartSplitEquiv (S.freeChartIntegerTests D) d i))) j) ∧
    ∀ i : Fin source.width,
      F.contents input F.depth (1 + 2 * count + i.val) = source.contents input source.depth
        i.val := by
  intro tests count A V F hWidth hDepth
  let P := qeFreeProjectionFrame source q S.tests D d base t L W workspace clock
  let family := augmentedProjectedFamily freeChartSplitEquiv (S.freeChartIntegerTests D) d
  obtain ⟨hFrame, hSaved⟩ := qeFreeProjectionFrame_reads_of_capacity
    (source := source) (q := q) (D := D) (d := d) (t := t) (L := L) (W := W) (base := base)
    (workspace := workspace) (clock := clock) S hStateDegree hCap hd hn hm hD hWeight
    caps gram hFlat input hRead hWidth hDepth
  have hPrefix (i : Fin count) (bit : Fin (Wd q)) :
      P.contents input P.depth (0 + (i.val * Wd q + bit.val)) =
        polynomialPrefixBits (radixWordPolynomial base (family i)) bit := by
    rw [Nat.zero_add]
    exact hFrame i bit
  constructor
  · intro j
    exact qeFreeProjectionSignBank_reads_constant (source := P) (q := q) (tests := count)
      (base := base) (offset := 0) (sideBase := count * Wd q) (extra := source.width) input family
      hSigned hPrefix (fun x : Fin 0 => x.elim0) j
  · intro i
    exact (qeFreeProjectionSignBank_saved (source := P) (q := q) (tests := count) (offset := 0)
      (sideBase := count * Wd q) input i).trans (hSaved i)

/-- Reading the constant words gives the canonical projection profile and
leaves the preceding frame available after that profile. -/
theorem qeFreeProjectedSignFrame_reads {source : LayerSchedule} {workspace clock : ℕ}
    (limit stage : ℕ) (shape : RealQEShape) (within : stage ≤ limit)
    (S : BlockState []) (description : (renegarAugmentedParameters (limit + 1) shape
      stage).Describes S)
    (input : Fin source.literalCount → Bool)
    (hRead : SamplingLiftCoefficientReader (renegarSturmWordExponent (limit + 1) shape)
      (source.contents input source.depth)
      (fun i => radixPolynomial (renegarSturmRadix (limit + 1) shape) (S.polynomial i))) :
    let p := renegarAugmentedParameters (limit + 1) shape stage
    let q := renegarSturmWordExponent (limit + 1) shape
    let base := renegarSturmRadix (limit + 1) shape
    let t := renegarBlockScale shape
    let L := freeChartShapeSize t stage
    let W := freeChartWeight p.weight p.degree
    let tests := S.tests * (p.degree + 1)
    let count := qeFreeProjectionCount tests p.evenDegree
    let A := qeFreeChartInputSchedule source q S.tests p.degree AddressedGate.copy
    let V := augmentedProjectionColumnWorker (bitSource A.width) q 1 0 tests p.evenDegree base t L W
    let F := qeFreeProjectedSignFrame source q S.tests p.degree p.evenDegree base t L W
      workspace clock
    (∀ i, i < max 1 count → (V i).width ≤ workspace) →
    (∀ i, i < max 1 count → (V i).depth ≤ clock) →
    (∀ j : Fin (1 + 2 * count),
      F.contents input F.depth j.val =
        qeRetainedRowBits (fun i => SignType.sign (samplingBaseEval (fun x : Fin 0 => x.elim0)
          (augmentedProjectedFamily freeChartSplitEquiv (S.freeChartIntegerTests p.degree)
            p.evenDegree i))) j) ∧
    ∀ i : Fin source.width,
      F.contents input F.depth (1 + 2 * count + i.val) = source.contents input source.depth
        i.val := by
  intro p q base t L W tests count A V F hWidth hDepth
  have caps := renegarFreeChart_capacity_describes limit stage shape within S description
  obtain ⟨hn, hm, hD, hd, _, _, hWeight⟩ :=
    renegarFreeChart_projection_input_bounds limit stage shape within S description
  obtain ⟨gram, hFlat⟩ := renegarFreeChart_projection_capacity limit stage shape within
  have hSigned := renegarFreeAugmentedColumn_signedFits limit stage shape within S description
  exact qeFreeSignFrame_reads_of_capacity (source := source) (q := q) (D := p.degree)
    (d := p.evenDegree) (t := t) (L := L) (W := W) (base := base) (workspace := workspace)
    (clock := clock) S description.degree_le p.degree_le_evenDegree_sub_one hd hn hm hD hWeight
    caps gram hFlat hSigned input hRead hWidth hDepth

end RelativizedClasses
