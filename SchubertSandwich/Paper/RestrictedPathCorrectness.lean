import SchubertSandwich.Paper.NonadjacentDescents
import SchubertSandwich.Paper.RestrictedPathRepresentation
import SchubertSandwich.Paper.RestrictedPathVerifier
import SchubertSandwich.Paper.RestrictedPathPadding

/-! # Checking exactly the padded crossing chains -/

namespace Sandwich

open Encodings Schubert Schubert.FinPermutation SchubertIntersections

/-- On a product of separated factors, the active cuts are exactly its factor indices. -/
theorem pathCutDescent_iff_mem {z : List Bool} (hvalid : ValidPermutationTriple z)
    (cuts : List (Fin (inputDimension z - 1)))
    (hcuts : cuts.Pairwise (fun i j => i.val + 1 < j.val))
    (hv : inputPermutation 1 z hvalid = (cuts.map simpleCutSwap).prod)
    (cut : Fin (inputDimension z - 1)) :
    pathCutDescent z cut.val ↔ cut ∈ cuts := by
  let a := adjacentPositionOfIndex cut
  change inputPermutation 1 z hvalid a.right < inputPermutation 1 z hvalid a.left ↔ _
  rw [hv]
  exact nonadjacentProduct_descent_iff hcuts cut

/-- An accepted witness has two in-range endpoints at every cut. -/
theorem restrictedPathCheck_endpoints {z witness : List Bool} (hn : 0 < inputDimension z)
    (h : restrictedPathCheck z witness) (j : Fin (inputDimension z - 1)) :
    pathEndpoint (inputDimension z) witness j.val 0 < inputDimension z ∧
      pathEndpoint (inputDimension z) witness j.val 1 < inputDimension z := by
  have hs := h.2.2 j.val j.isLt
  unfold pathSlotCheck at hs
  dsimp only at hs
  split at hs
  · exact ⟨hs.1.trans hs.2.1, hs.2.1⟩
  · rw [hs.1, hs.2]
    exact ⟨hn, hn⟩

private theorem pathSlotCheck_active {z witness : List Bool} (hvalid : ValidPermutationTriple z)
    (j : Fin (inputDimension z - 1)) (hdesc : pathCutDescent z j.val)
    (h : ∀ cut : Fin (inputDimension z - 1), pathEndpoint (inputDimension z) witness cut.val 0 <
      inputDimension z ∧ pathEndpoint (inputDimension z) witness cut.val 1 < inputDimension z) :
    pathSlotCheck z witness j.val ↔ MonkStep j
      (monkPathVertex (inputPermutation 0 z hvalid) (pathWitnessEdges witness h) j.val)
      (pathWitnessEdges witness h j) := by
  unfold pathSlotCheck
  dsimp only
  rw [ite_eq_left hdesc, pathState_eq_monkPathVertex z witness hvalid h (j.val + 1) (by omega),
    pathState_eq_monkPathVertex z witness hvalid h j.val j.isLt.le,
    pathInversionCount_of_permutation, pathInversionCount_of_permutation,
    monkPathVertex_succ _ _ j]
  unfold MonkStep
  have hq := (h j).2
  constructor
  · rintro ⟨hpq, _, hp, hj, hlen⟩
    exact ⟨hpq, hp, hj, hlen⟩
  · rintro ⟨hpq, hp, hj, hlen⟩
    exact ⟨hpq, hq, hp, hj, hlen⟩

private theorem pathSlotCheck_inactive {z witness : List Bool} (j : Fin (inputDimension z - 1))
    (hdesc : ¬pathCutDescent z j.val)
    (h : ∀ cut : Fin (inputDimension z - 1), pathEndpoint (inputDimension z) witness cut.val 0 <
      inputDimension z ∧ pathEndpoint (inputDimension z) witness cut.val 1 < inputDimension z) :
    pathSlotCheck z witness j.val ↔
      (pathWitnessEdges witness h j).1.val = 0 ∧ (pathWitnessEdges witness h j).2.val = 0 := by
  unfold pathSlotCheck
  dsimp only
  rw [ite_eq_right hdesc]
  rfl

/-- After the endpoint bounds are known, the verifier is exactly the typed fixed-slot chain. -/
theorem restrictedPathCheck_iff_paddedChain {z witness : List Bool}
    (hvalid : ValidPermutationTriple z)
    (cuts : List (Fin (inputDimension z - 1)))
    (hcuts : cuts.Pairwise (fun i j => i.val + 1 < j.val))
    (hv : inputPermutation 1 z hvalid = (cuts.map simpleCutSwap).prod)
    (h : ∀ cut : Fin (inputDimension z - 1), pathEndpoint (inputDimension z) witness cut.val 0 <
      inputDimension z ∧ pathEndpoint (inputDimension z) witness cut.val 1 < inputDimension z) :
    restrictedPathCheck z witness ↔
      witness.length = pathWitnessLength z ∧
        PaddedMonkChain cuts (inputPermutation 0 z hvalid) (inputPermutation 2 z hvalid)
          (pathWitnessEdges witness h) := by
  let n := inputDimension z
  have hend := pathState_eq_monkPathVertex z witness hvalid h (n - 1) le_rfl
  have htarget : pathInputWords z 2 = pathPermutationWords (inputPermutation 2 z hvalid) :=
    pathInputWords_of_valid z hvalid 2
  have hdesc (cut : Fin (n - 1)) := pathCutDescent_iff_mem hvalid cuts hcuts hv cut
  unfold restrictedPathCheck PaddedMonkChain
  rw [hend, htarget, (pathPermutationWords_injective n).eq_iff]
  constructor
  · rintro ⟨hlen, hfinal, hslots⟩
    refine ⟨hlen, hfinal, ?_, ?_⟩
    · intro cut hmem
      exact (pathSlotCheck_active hvalid cut ((hdesc cut).mpr hmem) h).mp
        (hslots cut.val cut.isLt)
    · intro cut hmem
      exact (pathSlotCheck_inactive cut (fun hd => hmem ((hdesc cut).mp hd)) h).mp
        (hslots cut.val cut.isLt)
  · rintro ⟨hlen, hfinal, hactive, hidle⟩
    refine ⟨hlen, hfinal, ?_⟩
    intro j hj
    let cut : Fin (n - 1) := ⟨j, hj⟩
    by_cases hm : cut ∈ cuts
    · exact (pathSlotCheck_active hvalid cut ((hdesc cut).mpr hm) h).mpr (hactive cut hm)
    · exact (pathSlotCheck_inactive cut (fun hd => hm ((hdesc cut).mp hd)) h).mpr (hidle cut hm)

end Sandwich
