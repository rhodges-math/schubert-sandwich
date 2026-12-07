import SchubertSandwich.RangeAvoidance.UniformTreeFieldsFP
import SchubertSandwich.RangeAvoidance.UniformTreeRecordValidity
import SchubertSandwich.RangeAvoidance.UniformTreeLocalFP

/-!
# Effective stored-subtree positions

An address level and side identify either a completed left sibling or a failed child. The root
reader counts only preceding right turns, and every selected subtree is checked by descent.
-/

namespace RangeAvoidance

open Complexity
open LinearProgramming

/-- The level-and-side position guard is polynomial-time on the decoded record. -/
theorem failureSubtreePosition_fpPred {width height level : List Bool → ℕ}
    {code : List Bool → List Bool} {side : List Bool → Bool}
    (hheight : UnaryFn height) (hlevel : UnaryFn level) (hcode : code ∈ FP)
    (hside : (fun z => [side z]) ∈ FP) :
    FPPred fun z => failureSubtreePosition
      (decodeFailureRecord (width z) (height z) (code z)) (level z) (side z) := by
  have haddress := failureAddress_mem_FP hheight hcode
  have hlength := UnaryFn.length haddress
  have hfalse : FPPred fun z => side z = false :=
    (FPPred.of_flag hside).not.of_iff (fun z => by cases side z <;> simp)
  exact (FPPred.eq hlevel hlength).or
    ((FPPred.lt hlevel hlength).and ((FPPred.getBit haddress hlevel).and hfalse))

/-- Reading the selected subtree address is polynomial-time. -/
theorem failureSubtreePath_mem_FP {width height level : List Bool → ℕ}
    {code : List Bool → List Bool} {side : List Bool → Bool}
    (hheight : UnaryFn height) (hlevel : UnaryFn level) (hcode : code ∈ FP)
    (hside : (fun z => [side z]) ∈ FP) :
    (fun z => failureSubtreePath (decodeFailureRecord (width z) (height z) (code z))
      (level z) (side z)) ∈ FP :=
  Cobham.appendFn_mem_FP (take_mem_FP (failureAddress_mem_FP hheight hcode) hlevel) hside

/-- Reading the sibling or failed-child root at an effective level is polynomial-time. -/
theorem failureSubtreeRoot_mem_FP {width height level : List Bool → ℕ}
    {code : List Bool → List Bool} {side : List Bool → Bool}
    (hwidth : UnaryFn width) (hheight : UnaryFn height) (hlevel : UnaryFn level)
    (hcode : code ∈ FP) (hside : (fun z => [side z]) ∈ FP) :
    (fun z => (failureSubtreeRoot (zeroWord (width z))
      (decodeFailureRecord (width z) (height z) (code z)) (level z) (side z)).val) ∈ FP := by
  have haddress := failureAddress_mem_FP hheight hcode
  have hcount := Encodings.countTrue_unary (take_mem_FP haddress hlevel)
  have hsibling := failureRootAt_decode_mem_FP hwidth hheight hcode
    (hcount.add (UnaryFn.const 2))
  have hchild := failureRootSlot_mem_FP hwidth hheight hcode
    (UnaryFn.ite (FPPred.of_flag hside) (UnaryFn.const 1) (UnaryFn.const 0))
  apply mem_FP_of_eq (FPPred.ite_mem_FP
    (FPPred.lt hlevel (UnaryFn.length haddress)) hsibling hchild)
  intro z
  unfold failureSubtreeRoot
  change _ = (if level z < (failureAddress (height z) (code z)).length then
    (decodeFailureRecord (width z) (height z) (code z)).leftSiblings.getD
      (((failureAddress (height z) (code z)).take (level z)).count true) (zeroWord (width z))
    else if side z then failureRootSlot (width z) (height z) (code z) 1
      else failureRootSlot (width z) (height z) (code z) 0).val
  by_cases hlevel' : level z < (failureAddress (height z) (code z)).length
  · simp only [hlevel', ↓reduceIte, failureRootAt, List.getD_cons_succ]
  · simp only [hlevel', ↓reduceIte]
    cases side z <;> rfl

/-- A wrong leaf in the selected stored subtree is polynomial-time checkable. -/
theorem failureSubtree_leaf_fpPred {C input code path : List Bool → List Bool}
    {m height level : List Bool → ℕ} {side : List Bool → Bool}
    (hC : C ∈ FP) (hm : UnaryFn m) (hinput : input ∈ FP) (hcode : code ∈ FP)
    (hpath : path ∈ FP) (hheight : UnaryFn height) (hlevel : UnaryFn level)
    (hside : (fun z => [side z]) ∈ FP) :
    FPPred fun z => let r := decodeFailureRecord (m (input z)) (height z) (code z)
      treeRefutes (iteratedMap (uniformTransition C m (input z)))
        (fun p => pairTreeLeaf (m (input z)) (failureSubtreePath r (level z) (side z) ++ p))
        (failureSubtreeHeight (height z) (level z))
        (failureSubtreeRoot (zeroWord (m (input z))) r (level z) (side z)) (.leaf (path z)) := by
  have hroot := failureSubtreeRoot_mem_FP (hm.comp hinput) hheight hlevel hcode hside
  have hprefix := failureSubtreePath_mem_FP (width := fun z => m (input z))
    hheight hlevel hcode hside
  exact treeRefutes_leaf_fpPred hC hm hinput hroot hpath hprefix
    ((hheight.sub hlevel).sub (UnaryFn.const 1))
    (fun z => (failureSubtreeRoot (zeroWord (m (input z)))
      (decodeFailureRecord (m (input z)) (height z) (code z)) (level z) (side z)).property)

/-- A smaller compatible parent in the selected stored subtree is polynomial-time checkable. -/
theorem failureSubtree_parent_fpPred {C input code path candidate : List Bool → List Bool}
    {m height level : List Bool → ℕ} {side : List Bool → Bool}
    (hC : C ∈ FP) (hm : UnaryFn m) (hinput : input ∈ FP) (hcode : code ∈ FP)
    (hpath : path ∈ FP) (hcandidate : candidate ∈ FP)
    (hheight : UnaryFn height) (hlevel : UnaryFn level)
    (hside : (fun z => [side z]) ∈ FP)
    (hcandidateLength : ∀ z, (candidate z).length = m (input z)) :
    FPPred fun z => let r := decodeFailureRecord (m (input z)) (height z) (code z)
      treeRefutes (iteratedMap (uniformTransition C m (input z)))
        (fun p => pairTreeLeaf (m (input z)) (failureSubtreePath r (level z) (side z) ++ p))
        (failureSubtreeHeight (height z) (level z))
        (failureSubtreeRoot (zeroWord (m (input z))) r (level z) (side z))
        (.parent (path z) ⟨candidate z, hcandidateLength z⟩) := by
  have hroot := failureSubtreeRoot_mem_FP (hm.comp hinput) hheight hlevel hcode hside
  exact treeRefutes_parent_fpPred hC hm hinput hroot hpath hcandidate
    ((hheight.sub hlevel).sub (UnaryFn.const 1))
    (fun z => (failureSubtreeRoot (zeroWord (m (input z)))
      (decodeFailureRecord (m (input z)) (height z) (code z)) (level z) (side z)).property)
    hcandidateLength _

end RangeAvoidance
