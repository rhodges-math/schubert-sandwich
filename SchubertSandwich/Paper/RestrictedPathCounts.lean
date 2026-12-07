import SchubertSandwich.Paper.RestrictedPathCompactEquiv
import SchubertSandwich.RelativizedClasses.WitnessCardinality

/-! # Restricted witnesses count precisely the saturated crossing chains -/

noncomputable section

namespace Sandwich

open Complexity Encodings RelativizedClasses SchubertIntersections
open scoped Classical

private def acceptedPathBitsEquiv {code : List Bool} (hr : NonadjacentSchubertCode code) :
    let z := paperTripleToInternal code
    {bits : Fin (compactPathWitnessLength z) → Bool //
      pair code (List.ofFn bits) ∈ compactPathVerifier} ≃
      {witness : List Bool // compactPathCheck z witness} := by
  let z := paperTripleToInternal code
  let len := compactPathWitnessLength z
  have hcheck (bits : Fin len → Bool) :
      pair code (List.ofFn bits) ∈ compactPathVerifier ↔
        compactPathCheck z (List.ofFn bits) := by
    simp only [compactPathVerifier, Set.mem_ofPred_eq, pairFst_pair, pairSnd_pair, hr,
      true_and, z]
  exact (Equiv.subtypeEquivRight hcheck).trans
    (exactWitnessListsEquiv len (compactPathCheck z) (fun _ h => h.1))

attribute [local irreducible] inputDimension inputPermutation compactPathCheck

/-- On an allowed code, the count of accepted binary strings is the number of
saturated crossing chains at the nonadjacent cuts. -/
theorem restrictedWitnessCount_eq_card_chains {code : List Bool} (hpaper : PaperTripleValid code)
    (cuts : List (Fin (inputDimension (paperTripleToInternal code) - 1)))
    (hcuts : cuts.Pairwise (fun i j => i.val + 1 < j.val))
    (hv : inputPermutation 1 (paperTripleToInternal code)
        (validPermutationTriple_translation hpaper) =
      (cuts.map simpleCutSwap).prod) :
    let z := paperTripleToInternal code
    let hinternal := validPermutationTriple_translation hpaper
    witnessCount compactPathVerifier (compactPathWitnessLength z) code =
      Nat.card {edges : Fin cuts.length → Fin (inputDimension z) × Fin (inputDimension z) //
        MonkChain cuts.get (inputPermutation 0 z hinternal) (inputPermutation 2 z hinternal)
          edges} := by
  let z := paperTripleToInternal code
  let hinternal := validPermutationTriple_translation hpaper
  let u := inputPermutation 0 z hinternal
  let w := inputPermutation 2 z hinternal
  have hn : 0 < inputDimension z := by
    rw [inputDimension_translation hpaper]
    exact paperRank_pos hpaper
  have hr : NonadjacentSchubertCode code := ⟨hpaper, cuts, hcuts, hv⟩
  change witnessCount compactPathVerifier (compactPathWitnessLength z) code =
    Nat.card {edges : Fin cuts.length → Fin (inputDimension z) × Fin (inputDimension z) //
      MonkChain cuts.get u w edges}
  rw [witnessCount_eq_natCard]
  exact Nat.card_congr ((acceptedPathBitsEquiv hr).trans
    (compactPathEquiv hn hinternal cuts hcuts hv))

/-- A code outside the restriction has no accepted witnesses. -/
theorem restrictedWitnessCount_of_not_mem {code : List Bool} (h : ¬NonadjacentSchubertCode code) :
    witnessCount compactPathVerifier
      (compactPathWitnessLength (paperTripleToInternal code)) code = 0 := by
  unfold witnessCount
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro bits _
  simp only [compactPathVerifier, Set.mem_ofPred_eq, pairFst_pair, pairSnd_pair,
    h, false_and, not_false_eq_true]

end Sandwich
