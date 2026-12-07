import SchubertSandwich.Paper.RawEventSemantics
import SchubertSandwich.Paper.BinaryPointwise
import SchubertSandwich.Paper.SourceCenterAccuracy
import SchubertSandwich.Paper.RawBoundaryCounts

/-! # Pointwise bounds for the uniform predicates

The computed coefficient records and the guarded decoder give the geometric
count bounds in the main branch. The other branches count exactly.
-/

namespace Sandwich

open Encodings CubeCovers CompactIncidence RelativizedClasses
open scoped Classical

attribute [local irreducible] inputDimension inputWordLength inputWordLabel inputOccurrenceCount
  sourceCenterCoefficientData SchubertIntersections.schubertCoefficient rawLower rawUpper

/-- The raw predicates satisfy every binary-seed sandwich bound in the main branch. -/
private theorem raw_main_pointwise (y : List Bool) (hy : NontrivialCode y) :
    let hz := hy.1.1.2.1
    let c := SchubertIntersections.schubertCoefficient
      (inputPermutation 0 (inputTriple y) hz) (inputPermutation 1 (inputTriple y) hz)
      (inputPermutation 2 (inputTriple y) hz)
    let L := fun seed : Fin (rawSeedLength y) → Bool =>
      acceptedBits (fun bits => rawLower (verifierCode y (List.ofFn seed) bits))
        (rawWitnessLength y)
    let U := fun seed : Fin (rawSeedLength y) → Bool =>
      acceptedBits (fun bits => rawUpper (verifierCode y (List.ofFn seed) bits))
        (rawWitnessLength y)
    ∀ seed, L seed ⊆ U seed ∧ (L seed).card ≤ c ∧ c ≤ (U seed).card := by
  dsimp only
  generalize hseedLength : rawSeedLength y = m
  generalize hwitnessLength : rawWitnessLength y = l
  have hm := hseedLength.symm.trans (rawSeedLength_of_nontrivial hy)
  have hl := hwitnessLength.symm.trans (rawWitnessLength_of_nontrivial hy)
  clear hseedLength hwitnessLength
  subst m
  subst l
  have hz : ValidPermutationTriple (inputTriple y) := hy.1.1.2.1
  apply binary_pointwise (inputRank y) hy.2
    (inputPermutation 0 (inputTriple y) hz) (inputPermutation 1 (inputTriple y) hz)
    (inputPermutation 2 (inputTriple y) hz) ((inputIsBalanced_iff (inputTriple y) hz).mp hy.1.2)
    (inputAccuracy y) (sourceCenterCoefficientData (inputTriple y) (inputAccuracy y))
    (fun index => sourceCenterCoefficientData_accurate (inputTriple y) hz hy.1.2
      (inputAccuracy y) index)
    (fun seed bits => rawLower (verifierCode y seed bits))
    (fun seed bits => rawUpper (verifierCode y seed bits))
  · intro seed bits
    have hcode := validVerifier_code y (List.ofFn seed) (List.ofFn bits)
      (by simp only [List.length_ofFn, rawSeedLength_of_nontrivial hy])
      (by simp only [List.length_ofFn, rawWitnessLength_of_nontrivial hy])
    have hmain :
        NontrivialCode (verifierData (verifierCode y (List.ofFn seed) (List.ofFn bits))) := by
      simpa only [verifierInput_verifierCode] using hy
    generalize hwire : verifierCode y (List.ofFn seed) (List.ofFn bits) = z at hcode hmain ⊢
    have hinput : verifierData z = y := by
      rw [← hwire]
      exact verifierInput_verifierCode _ _ _
    have hseed : verifierSeed z = List.ofFn seed := by
      rw [← hwire]
      exact verifierSeed_verifierCode _ _ _
    have hwitness : verifierWitness z = List.ofFn bits := by
      rw [← hwire]
      exact verifierWitness_verifierCode _ _ _
    subst y
    rw [← hseed, ← hwitness]
    exact rawLower_event_iff z hcode hmain
  · intro seed bits
    have hcode := validVerifier_code y (List.ofFn seed) (List.ofFn bits)
      (by simp only [List.length_ofFn, rawSeedLength_of_nontrivial hy])
      (by simp only [List.length_ofFn, rawWitnessLength_of_nontrivial hy])
    have hmain :
        NontrivialCode (verifierData (verifierCode y (List.ofFn seed) (List.ofFn bits))) := by
      simpa only [verifierInput_verifierCode] using hy
    generalize hwire : verifierCode y (List.ofFn seed) (List.ofFn bits) = z at hcode hmain ⊢
    have hinput : verifierData z = y := by
      rw [← hwire]
      exact verifierInput_verifierCode _ _ _
    have hseed : verifierSeed z = List.ofFn seed := by
      rw [← hwire]
      exact verifierSeed_verifierCode _ _ _
    have hwitness : verifierWitness z = List.ofFn bits := by
      rw [← hwire]
      exact verifierWitness_verifierCode _ _ _
    subst y
    rw [← hseed, ← hwitness]
    exact rawUpper_event_iff z hcode hmain

/-- Every raw input has both pointwise bounds, including the rejection branches. -/
theorem raw_sandwich_pointwise (y : List Bool) :
    let c := wireCoefficient y
    let L := fun seed : Fin (rawSeedLength y) → Bool =>
      acceptedBits (fun bits => rawLower (verifierCode y (List.ofFn seed) bits))
        (rawWitnessLength y)
    let U := fun seed : Fin (rawSeedLength y) → Bool =>
      acceptedBits (fun bits => rawUpper (verifierCode y (List.ofFn seed) bits))
        (rawWitnessLength y)
    ∀ seed, L seed ⊆ U seed ∧ (L seed).card ≤ c ∧ c ≤ (U seed).card := by
  by_cases hmain : NontrivialCode y
  · simpa only [wireCoefficient_of_valid hmain.1.1] using raw_main_pointwise y hmain
  let c := wireCoefficient y
  let L := fun seed : Fin (rawSeedLength y) → Bool =>
    acceptedBits (fun bits => rawLower (verifierCode y (List.ofFn seed) bits)) (rawWitnessLength y)
  let U := fun seed : Fin (rawSeedLength y) → Bool =>
    acceptedBits (fun bits => rawUpper (verifierCode y (List.ofFn seed) bits)) (rawWitnessLength y)
  change ∀ seed, L seed ⊆ U seed ∧ (L seed).card ≤ c ∧ c ≤ (U seed).card
  have hincluded (seed : Fin (rawSeedLength y) → Bool) : L seed ⊆ U seed := by
    apply acceptedBits_subset
    intro bits hbits
    exact (rawUpper_eq_true _).mpr
      (rawLowerAccept_implies_upper _ ((rawLower_eq_true _).mp hbits))
  have hcounts (seed : Fin (rawSeedLength y) → Bool) : (L seed).card = c ∧ (U seed).card = c := by
    by_cases hy : ValidCode y
    · change (L seed).card = wireCoefficient y ∧ (U seed).card = wireCoefficient y
      rw [wireCoefficient_of_valid hy]
      by_cases hb : BalancedCode y
      · have hn : inputRank y = 1 := by
          have hp := hy.2.2
          have hnot : ¬2 ≤ inputRank y := fun h => hmain ⟨hb, h⟩
          omega
        exact rawCounts_rank_one_coefficient y hb hn seed
      · exact rawCounts_off_degree_coefficient y (List.ofFn seed) hy hb
    · change (L seed).card = wireCoefficient y ∧ (U seed).card = wireCoefficient y
      rw [wireCoefficient_of_invalid hy]
      exact rawCounts_of_not_balanced y (List.ofFn seed) (hy ∘ And.left)
  exact fun seed => ⟨hincluded seed, (hcounts seed).1.le, (hcounts seed).2.ge⟩

end Sandwich
