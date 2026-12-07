import SchubertSandwich.RangeAvoidance.UniformTreeSubtreeFP
import SchubertSandwich.RangeAvoidance.UniformTreeRefutation

/-!
# The uniform polynomial-time tree-record refutation test

The checker reads one bounded level, a side bit, a path and a candidate label. Formatting, failure
preimages and the two local subtree challenges are checked by deterministic programs.
-/

namespace RangeAvoidance

open Complexity
open LinearProgramming

/-- One candidate preimage of the decoded failed child pair is polynomial-time checkable. -/
theorem failureCodePreimage_fpPred {C input code candidate : List Bool → List Bool}
    {m height : List Bool → ℕ} (hC : C ∈ FP) (hm : UnaryFn m) (hinput : input ∈ FP)
    (hcode : code ∈ FP) (hcandidate : candidate ∈ FP) (hheight : UnaryFn height)
    (hcandidateLength : ∀ z, (candidate z).length = m (input z)) :
    FPPred fun z => iteratedMap (uniformTransition C m (input z))
      (⟨candidate z, hcandidateLength z⟩ : List.Vector Bool (m (input z))) =
      ((decodeFailureRecord (m (input z)) (height z) (code z)).leftRoot,
        (decodeFailureRecord (m (input z)) (height z) (code z)).rightRoot) := by
  have hmap := iteratedMap_mem_FP hC hm hinput hcandidate hcandidateLength
  have hleft := failureRootSlot_mem_FP (hm.comp hinput) hheight hcode (UnaryFn.const 0)
  have hright := failureRootSlot_mem_FP (hm.comp hinput) hheight hcode (UnaryFn.const 1)
  apply (FPPred.eqString hmap (Cobham.appendFn_mem_FP hleft hright)).of_iff
  intro z
  constructor
  · intro h
    apply wordPair_injective (m (input z))
    exact h
  · intro h
    exact congrArg (fun output :
      List.Vector Bool (m (input z)) × List.Vector Bool (m (input z)) =>
        output.1.val ++ output.2.val) h

/-- Every branch of the bounded local tree-wire refutation is a polynomial-time predicate. -/
theorem failureCodeRefutes_fpPred {C input code path candidate : List Bool → List Bool}
    {m level : List Bool → ℕ} {side : List Bool → Bool}
    (hC : C ∈ FP) (hm : UnaryFn m) (hinput : input ∈ FP) (hcode : code ∈ FP)
    (hpath : path ∈ FP) (hcandidate : candidate ∈ FP) (hlevel : UnaryFn level)
    (hside : (fun z => [side z]) ∈ FP)
    (hcandidateLength : ∀ z, (candidate z).length = m (input z)) :
    FPPred fun z => failureCodeRefutes (iteratedMap (uniformTransition C m (input z)))
      (code z) (level z) (side z) (path z) ⟨candidate z, hcandidateLength z⟩ := by
  have hwidth := hm.comp hinput
  have hheight := ((UnaryFn.const 2).mul hwidth).add (UnaryFn.const 1)
  have hformat := canonicalFailureCode_fpPred hwidth hheight hcode
  have haddress := failureAddress_mem_FP hheight hcode
  have hdepth := FPPred.le hheight (UnaryFn.length haddress)
  have hpreimage := failureCodePreimage_fpPred hC hm hinput hcode hcandidate hheight
    hcandidateLength
  have hposition := failureSubtreePosition_fpPred (width := fun z => m (input z))
    hheight hlevel hcode hside
  have hleaf := failureSubtree_leaf_fpPred hC hm hinput hcode hpath hheight hlevel hside
  have hparent := failureSubtree_parent_fpPred hC hm hinput hcode hpath hcandidate
    hheight hlevel hside hcandidateLength
  exact hformat.not.or (hdepth.or (hpreimage.or (hposition.and (hleaf.or hparent))))

end RangeAvoidance
