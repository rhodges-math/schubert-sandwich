import SchubertSandwich.RangeAvoidance.UniformTreePath
import SchubertSandwich.RangeAvoidance.UniformTreeLeaf
import SchubertSandwich.RangeAvoidance.UniformOrder

/-!
# Polynomial-time local subtree challenges

A challenged node is recomputed from the stored root by following its path. A wrong leaf
or a smaller compatible parent is then checked by fixed-width equality and lexicographic comparison.
-/

namespace RangeAvoidance

open Complexity

/-- A wrong prescribed leaf is a uniform polynomial-time local refutation. -/
theorem treeRefutes_leaf_fpPred {C input root path basePath : List Bool → List Bool}
    {m height : List Bool → ℕ} (hC : C ∈ FP) (hm : UnaryFn m)
    (hinput : input ∈ FP) (hroot : root ∈ FP) (hpath : path ∈ FP) (hprefix : basePath ∈ FP)
    (hheight : UnaryFn height) (hrootLength : ∀ z, (root z).length = m (input z)) :
    FPPred fun z => treeRefutes (iteratedMap (uniformTransition C m (input z)))
      (fun p => pairTreeLeaf (m (input z)) (basePath z ++ p)) (height z)
      (⟨root z, hrootLength z⟩ : List.Vector Bool (m (input z))) (.leaf (path z)) := by
  have hnode := treeDescend_mem_FP hC hm hinput hroot hpath hrootLength
  have hleaf := pairTreeLeaf_mem_FP (hm.comp hinput) (Cobham.appendFn_mem_FP hprefix hpath)
  have hwrong := (LinearProgramming.FPPred.eqString hnode hleaf).not
  apply ((FPPred.eq (UnaryFn.length hpath) hheight).and hwrong).of_iff
  intro z
  change ((path z).length = height z ∧ _ ≠ _) ↔ _
  constructor
  · rintro ⟨hlen, hne⟩
    exact ⟨hlen, fun h => hne (congrArg (fun w : List.Vector Bool (m (input z)) => w.val) h)⟩
  · rintro ⟨hlen, hne⟩
    exact ⟨hlen, fun h => hne (Subtype.ext h)⟩

/-- A smaller parent with the same two children is a polynomial-time local refutation. -/
theorem treeRefutes_parent_fpPred {C input root path candidate : List Bool → List Bool}
    {m height : List Bool → ℕ} (hC : C ∈ FP) (hm : UnaryFn m)
    (hinput : input ∈ FP) (hroot : root ∈ FP) (hpath : path ∈ FP)
    (hcandidate : candidate ∈ FP) (hheight : UnaryFn height)
    (hrootLength : ∀ z, (root z).length = m (input z))
    (hcandidateLength : ∀ z, (candidate z).length = m (input z))
    (leaf : ∀ z : List Bool, List Bool → List.Vector Bool (m (input z))) :
    FPPred fun z => treeRefutes (iteratedMap (uniformTransition C m (input z)))
      (leaf z) (height z) (⟨root z, hrootLength z⟩ : List.Vector Bool (m (input z)))
      (.parent (path z) ⟨candidate z, hcandidateLength z⟩) := by
  have hnode := treeDescend_mem_FP hC hm hinput hroot hpath hrootLength
  have hnodeLength : ∀ z,
      ((treeDescend (iteratedMap (uniformTransition C m (input z)))
        (⟨root z, hrootLength z⟩ : List.Vector Bool (m (input z))) (path z)).val).length =
          m (input z) := fun z => (treeDescend (iteratedMap (uniformTransition C m (input z)))
            (⟨root z, hrootLength z⟩ : List.Vector Bool (m (input z))) (path z)).property
  have hless := sameLength_lex_fpPred hcandidate hnode
    (fun z => (hcandidateLength z).trans (hnodeLength z).symm)
  have hfirst := iteratedMap_mem_FP hC hm hinput hcandidate hcandidateLength
  have hsecond := iteratedMap_mem_FP hC hm hinput hnode hnodeLength
  have hcompatible := LinearProgramming.FPPred.eqString hfirst hsecond
  apply ((FPPred.lt (UnaryFn.length hpath) hheight).and (hless.and hcompatible)).of_iff
  intro z
  change ((path z).length < height z ∧
    (⟨candidate z, hcandidateLength z⟩ : List.Vector Bool (m (input z))) <
      treeDescend (iteratedMap (uniformTransition C m (input z)))
        ⟨root z, hrootLength z⟩ (path z) ∧ _) ↔ _
  simp only [treeRefutes]
  constructor
  · rintro ⟨hlen, hlt, heq⟩
    exact ⟨hlen, hlt, wordPair_injective (m (input z)) heq⟩
  · rintro ⟨hlen, hlt, heq⟩
    exact ⟨hlen, hlt, congrArg (fun output :
      List.Vector Bool (m (input z)) × List.Vector Bool (m (input z)) =>
        output.1.val ++ output.2.val) heq⟩

end RangeAvoidance
