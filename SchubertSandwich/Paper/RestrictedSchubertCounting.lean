import SchubertSandwich.SchubertIntersections.DivisorCoefficient
import SchubertSandwich.Paper.NonadjacentDescents
import SchubertSandwich.Paper.RestrictedPathCounts
import SchubertSandwich.RelativizedClasses.Padding

/-! # Polynomial witness verification for the restricted Schubert count -/

noncomputable section

namespace Sandwich

open Complexity Encodings RelativizedClasses SchubertIntersections
open scoped Classical

attribute [local irreducible] inputPermutation inputDimension schubertCoefficient

private theorem schubertNonadj_eq_witnessCount (code : List Bool) :
    schubertNonadj code =
      witnessCount compactPathVerifier (compactPathWitnessLength (paperTripleToInternal code))
        code := by
  by_cases hr : NonadjacentSchubertCode code
  · obtain ⟨h, cuts, hcuts, hv⟩ := hr
    rw [schubertNonadj_of_mem ⟨h, cuts, hcuts, hv⟩,
      schubert_of_translated (validPermutationTriple_translation h), hv,
      restrictedWitnessCount_eq_card_chains h cuts hcuts hv]
    have hsep : SeparatedMonkCuts cuts.get := by
      intro i j hij
      exact (List.pairwise_iff_getElem.mp hcuts) i.val j.val i.isLt j.isLt hij
    have hprod : simpleCutProduct cuts.get =
        (cuts.map (fun i => Schubert.FinPermutation.adjacentTransposition
          (Schubert.FinPermutation.adjacentPositionOfIndex i))).prod := by
      unfold simpleCutProduct
      rw [List.ofFn_get]
    rw [← hprod]
    exact schubertCoefficient_eq_card_monkChain cuts.get hsep _ _
  · rw [schubertNonadj_of_not_mem hr, restrictedWitnessCount_of_not_mem hr]

private theorem schubertNonadj_mem_SharpP : schubertNonadj ∈ SharpP :=
  mem_SharpP_of_unary_length (compactPathLength_unary paperTripleToInternal_mem_FP)
    compactPathVerifier_mem_P
    (schubertNonadj_eq_witnessCount)

/-- The sorted descents recognize Monk inputs. Exactly two fixed-width fields per descent
encode each saturated crossing path uniquely, and the checker runs in polynomial time. -/
theorem restrictedSchubertSharpP_spec :
    schubertNonadj ∈ SharpP ∧
      (∀ code (h : PaperTripleValid code),
        let v := inputPermutation 1 (paperTripleToInternal code)
          (validPermutationTriple_translation h)
        NonadjacentSchubertCode code ↔
          (simpleDescentCuts v).Pairwise (fun a b => a.val + 1 < b.val) ∧
          v = ((simpleDescentCuts v).map simpleCutSwap).prod) ∧
      (∀ code, schubertNonadj code =
        witnessCount compactPathVerifier (compactPathWitnessLength (paperTripleToInternal code))
          code) ∧
      compactPathVerifier ∈ P ∧
      ∀ code (h : PaperTripleValid code), NonadjacentSchubertCode code →
        let z := paperTripleToInternal code
        let hz := validPermutationTriple_translation h
        let cuts := simpleDescentCuts (inputPermutation 1 z hz)
        compactPathWitnessLength z = 2 * cuts.length * inputDimension z ∧
        Nonempty ({witness : List Bool // pair code witness ∈ compactPathVerifier} ≃
          {edges : Fin cuts.length → Fin (inputDimension z) × Fin (inputDimension z) //
            MonkChain cuts.get (inputPermutation 0 z hz) (inputPermutation 2 z hz) edges}) := by
  refine ⟨schubertNonadj_mem_SharpP, fun _ h => nonadjacentSchubertCode_iff_descents h,
    schubertNonadj_eq_witnessCount, compactPathVerifier_mem_P, fun code h hr => ?_⟩
  let z := paperTripleToInternal code
  let hz := validPermutationTriple_translation h
  let cuts := simpleDescentCuts (inputPermutation 1 z hz)
  obtain ⟨hcuts, hv⟩ := (nonadjacentSchubertCode_iff_descents h).mp hr
  have hn : 0 < inputDimension z := by
    rw [inputDimension_translation h]
    exact paperRank_pos h
  refine ⟨?_, ⟨(Equiv.subtypeEquivRight ?_).trans (compactPathEquiv hn hz cuts hcuts hv)⟩⟩
  · rw [compactPathWitnessLength, pathDescentCount_full hz cuts hcuts hv]
  · intro witness
    simp only [compactPathVerifier, Set.mem_ofPred_eq, pairFst_pair, pairSnd_pair, hr, true_and, z]

end Sandwich
