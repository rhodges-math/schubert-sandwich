import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Projection.Frame
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Projection.FrameReadPorts
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.ProjectInputCapacity
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.BlockRead

/-! # Exact coefficient and retained register readback for the free projection frame -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Wd (q : ℕ) := 2 ^ q * 2 ^ q

private theorem freeProjectionWorker_reads {source : LayerSchedule}
    {q m D d t L W base workspace clock slack : ℕ}
    (g : Fin m → MvPolynomial (Fin 1) ℤ)
    (hd : 1 < d) (hBound : ∀ i, (g i).totalDegree ≤ d - 1)
    (hDegree : ∀ i, (g i).totalDegree ≤ D)
    (hWeight : ∀ i, (intMagnitudeMeasure.mvCoefficients (Fin 1)).weight (g i) ≤ 2 ^ W)
    (hn : 3 ≤ t) (hm : WithinExponent L m) (hD : WithinExponent L d)
    (capacity : FreeChartCapacity m D d t L W base q slack)
    (gram : SamplingOriginalGramCapacity 1 0 d t L D W base q)
    (hFlat : 2 ^ samplingTarskiAddressExponent 1 d + samplingSturmInputDegree 1 d D < base)
    (input : Fin source.literalCount → Bool)
    (hRead : SamplingLiftCoefficientReader q (source.contents input source.depth)
      (fun i => radixPolynomial base (samplingFiberPolynomial freeChartSplitEquiv g i))) :
    let count := qeFreeProjectionCount m d
    let V := augmentedProjectionColumnWorker (bitSource source.width) q 1 0 m d base t L W
    let P := augmentedBlockProjectionBank source q 1 0 m d base t L W workspace clock
    (∀ i, i < max 1 count → (V i).width ≤ workspace) →
    (∀ i, i < max 1 count → (V i).depth ≤ clock) →
    ∀ (i : Fin count) (bit : Fin (Wd q)), P.contents input P.depth (i.val * Wd q + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base (augmentedProjectedFamily freeChartSplitEquiv
        g d i)) bit := by
  intro count V P hWidth hDepth i bit
  have hOriginal (j : Fin (samplingProjectionOrdinal m 1 d).size) :
      (projectedBlockFamily freeChartSplitEquiv g d j).totalDegree < base := by
    conv_lhs => rw [eq_C_of_isEmpty (projectedBlockFamily freeChartSplitEquiv g d j)]
    rw [totalDegree_C]
    exact Nat.zero_lt_of_lt capacity.degrees.radix
  exact augmentedProjectionBank_prefix (source := source) (q := q) (m := m) (n := 1) (b := 0)
    (d := d) (w := 1) (t := t) (L := L) (B := D) (W := W) (base := base) (workspace := workspace)
    (clock := clock) (slack := slack) freeChartSplitEquiv g hd hBound hDegree hWeight hn hm hD
    capacity.degrees capacity.word gram hFlat capacity.sturm input hRead i hOriginal bit
      hWidth hDepth

/-- Read exact augmented projection prefixes and retained bits under the free chart bounds. -/
theorem qeFreeProjectionFrame_reads_of_capacity {source : LayerSchedule}
    {q D d t L W base workspace clock slack : ℕ} (S : BlockState [])
    (hStateDegree : ∀ i, (S.polynomial i).totalDegree ≤ D) (hCap : D ≤ d - 1) (hd : 1 < d)
    (hn : 3 ≤ t) (hm : WithinExponent L (S.tests * (D + 1))) (hD : WithinExponent L d)
    (hWeight : ∀ i, (intMagnitudeMeasure.mvCoefficients (Fin 1)).weight (S.freeChartIntegerTests
      D i) ≤ 2 ^ W)
    (caps : FreeChartCapacity (S.tests * (D + 1)) D d t L W base q slack)
    (gram : SamplingOriginalGramCapacity 1 0 d t L D W base q)
    (hFlat : 2 ^ samplingTarskiAddressExponent 1 d + samplingSturmInputDegree 1 d D < base)
    (input : Fin source.literalCount → Bool)
    (hRead : SamplingLiftCoefficientReader q (source.contents input source.depth)
      (fun i => radixPolynomial base (S.polynomial i))) :
    let tests := S.tests * (D + 1)
    let count := qeFreeProjectionCount tests d
    let A := qeFreeChartInputSchedule source q S.tests D AddressedGate.copy
    let V := augmentedProjectionColumnWorker (bitSource A.width) q 1 0 tests d base t L W
    let F := qeFreeProjectionFrame source q S.tests D d base t L W workspace clock
    (∀ i, i < max 1 count → (V i).width ≤ workspace) →
    (∀ i, i < max 1 count → (V i).depth ≤ clock) →
    (∀ (i : Fin count) (bit : Fin (Wd q)),
      F.contents input F.depth (i.val * Wd q + bit.val) =
        polynomialPrefixBits (radixWordPolynomial base
          (augmentedProjectedFamily freeChartSplitEquiv (S.freeChartIntegerTests D) d i)) bit) ∧
    ∀ i : Fin source.width,
      F.contents input F.depth (count * Wd q + i.val) = source.contents input source.depth
        i.val := by
  intro tests count A V F hWidth hDepth
  let g := S.freeChartIntegerTests D
  let H := bitSource A.width
  let args : Fin H.literalCount → Bool := fun j => A.contents input A.depth j.val
  let B := augmentedBlockProjectionBank H q 1 0 tests d base t L W workspace clock
  have hDegree (i : Fin tests) : (g i).totalDegree ≤ D :=
    S.freeChartIntegerTests_degree_le hStateDegree i
  have hBound (i : Fin tests) : (g i).totalDegree ≤ d - 1 := (hDegree i).trans hCap
  obtain ⟨hPorts, hKeep⟩ := qeFreeChartInput_reads_freeState S input hRead
    caps.derivativeDegree hStateDegree
  have hRegisters : H.contents args 0 = A.contents input A.depth := by
    funext j
    by_cases h : j < A.width
    · exact bitSource_contents args ⟨j, h⟩
    · exact (contents_zero_outside H args 0 j h).trans
        (contents_zero_outside A input A.depth j h).symm
  have hCoeffs : SamplingLiftCoefficientReader q (H.contents args H.depth)
      (fun i => radixPolynomial base (samplingFiberPolynomial freeChartSplitEquiv g i)) := by
    change SamplingLiftCoefficientReader q (H.contents args 0) _
    rw [hRegisters]
    exact hPorts
  have hColumns := freeProjectionWorker_reads (source := H) (q := q) (m := tests)
    (D := D) (d := d) (t := t) (L := L) (W := W) (base := base)
    (workspace := workspace) (clock := clock) g hd hBound hDegree hWeight hn hm hD caps
    gram hFlat args hCoeffs hWidth hDepth
  have hSize : count * Wd q ≤ B.width := B.resultCount_le
  obtain ⟨hProjected, hSaved⟩ := qeProjectionFrame_read A B (count * Wd q)
    (tests * Wd q) source.width input hSize
  constructor
  · intro i bit
    let j : Fin (count * Wd q) := ⟨i.val * Wd q + bit.val, block_address_lt i bit⟩
    have h := hProjected j
    change F.contents input F.depth (i.val * Wd q + bit.val) =
      B.contents args B.depth (i.val * Wd q + bit.val) at h
    exact h.trans (hColumns i bit)
  · intro i
    exact (hSaved i).trans (hKeep i)

end RelativizedClasses
