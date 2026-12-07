import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.InputRead
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.ProjectInputSplit
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Projection.SignsCapacity
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.LiftBank.Operands

/-! # Exact derivative and signed-column ports for the final projection frame -/

namespace PolynomialSystems

open RelativizedClasses

/-- The signed word bound applies in the joint order of the two projected families. -/
theorem renegarFreeAugmentedColumn_signedFits (limit stage : ℕ) (shape : RealQEShape)
    (within : stage ≤ limit) (S : BlockState [])
    (description : (renegarAugmentedParameters (limit + 1) shape stage).Describes S) :
    let p := renegarAugmentedParameters (limit + 1) shape stage
    let q := renegarSturmWordExponent (limit + 1) shape
    let g := S.freeChartIntegerTests p.degree
    ∀ i, signedWordFits (2 ^ q) ((augmentedProjectedFamily freeChartSplitEquiv g p.evenDegree
      i).coeff 0) := by
  intro p q g i
  obtain ⟨hOriginal, hSparse⟩ :=
    renegarFreeChartProjection_signedFits limit stage shape within S description freeChartSplitEquiv
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [augmentedProjectedFamily, Fin.addCases_left]
    exact hOriginal j
  · rw [augmentedProjectedFamily, Fin.addCases_right]
    exact hSparse j

end PolynomialSystems

namespace RelativizedClasses

open PolynomialSystems Polynomial MvPolynomial

private abbrev Wd (q : ℕ) := 2 ^ q * 2 ^ q
private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Apply the derivative bank to the exact free-state reader. Its prefix is
in the final chart's fiber order and its suffix retains the previous frame. -/
theorem qeFreeChartInput_reads_freeState {source : LayerSchedule} {q D base : ℕ}
    (S : BlockState []) (input : Fin source.literalCount → Bool)
    (hRead : SamplingLiftCoefficientReader q (source.contents input source.depth)
      (fun i => radixPolynomial base (S.polynomial i)))
    (hWidth : D + 1 ≤ 2 ^ q) (hDegree : ∀ i, (S.polynomial i).totalDegree ≤ D) :
    let A := qeFreeChartInputSchedule source q S.tests D AddressedGate.copy
    SamplingLiftCoefficientReader q (A.contents input A.depth)
      (fun i => radixPolynomial base (samplingFiberPolynomial freeChartSplitEquiv
        (S.freeChartIntegerTests D) i)) ∧
    ∀ i : Fin source.width, A.contents input A.depth (S.tests * (D + 1) * Wd q + i.val) =
      source.contents input source.depth i.val := by
  intro A
  let p (i : Fin S.tests) : MvPolynomial (Fin 1) ℤ := S.polynomial i
  let f (i : Fin S.tests) := freeCoordinatePolynomial (p i)
  have hRead' : SamplingLiftCoefficientReader q (source.contents input source.depth)
      (fun i => radixPolynomial base (p i)) := hRead
  have hBase (i : Fin S.tests) (j : Fin (Wd q)) :
      (AddressedGate.copy (i.val * Wd q + j.val)).eval (source.contents input source.depth) =
        polynomialPrefixBits ((f i).map (Int.castRingHom (Word q))) j := by
    obtain ⟨slot, bit, h⟩ := exists_block_address j
    have hj : j = polynomialPrefixAddress slot bit := Fin.ext h
    rw [AddressedGate.eval, hj, polynomialPrefixBits_at, Polynomial.coeff_map, Int.coe_castRingHom]
    have hi := hRead' i slot bit
    change _ = modularBit ((radixPolynomial base (p i)).coeff slot.val : Word q) bit at hi
    rw [radixPolynomial_uniqueAlgEquiv] at hi
    exact hi
  have hDegree' (i : Fin S.tests) : (f i).natDegree ≤ D :=
    (natDegree_freeCoordinatePolynomial_le (p i)).trans (hDegree i)
  obtain ⟨hTests, hKeep⟩ :=
    qeFreeChartInputSchedule_reads AddressedGate.copy input f hBase hWidth hDegree'
  refine ⟨?_, hKeep⟩
  intro i slot bit
  have h := hTests i (polynomialPrefixAddress slot bit)
  rw [polynomialPrefixBits_at, Polynomial.coeff_map, Int.coe_castRingHom] at h
  change A.contents input A.depth
      (i.val * Wd q + (slot.val * 2 ^ q + bit.val)) =
    modularBit ((radixPolynomial base
      (samplingFiberPolynomial freeChartSplitEquiv (S.freeChartIntegerTests D) i)).coeff slot.val
        : Word q) bit
  rw [samplingFiberInput_freeChart, S.freeChartIntegerTests_radix]
  exact h

end RelativizedClasses
