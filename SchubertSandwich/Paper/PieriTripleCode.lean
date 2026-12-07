import SchubertSandwich.Paper.PieriNaturalKeyFP
import SchubertSandwich.Encodings.PermutationCodeWrite

/-! # The external code of the Pieri triple

Adding one to the three natural readers gives the external positive-entry encoding.
-/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- Write the initial, column, and target permutations in external format. -/
def pieriTripleCode (m : ℕ) (left right : ℕ → ℕ) : List Bool :=
  let n := pieriRank m
  permutationCode n
    ((List.range n).map fun row => pieriNaturalInitial m left right row + 1)
    ((List.range n).map fun row => pieriNaturalColumn m left right row + 1)
    ((List.range n).map fun row => pieriNaturalTarget m left right row + 1)

private theorem indexedUnary_lift {F : List Bool → ℕ → ℕ}
    (hF : UnaryFn fun wire => F (pairFst wire) (pairSnd wire).length) :
    UnaryFn fun wire => F (pairFst (pairFst wire)) (pairSnd wire).length := by
  have hread := hF.comp (mem_FP_pair
    (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) pairSnd_mem_FP)
  simpa only [pairFst_pair, pairSnd_pair, Function.comp_apply] using hread

/-- The total external Pieri writer is polynomial-time from unary interval endpoint readers. -/
theorem pieriTripleCode_mem_FP {M : List Bool → ℕ} {L R : List Bool → ℕ → ℕ}
    (hM : UnaryFn M) (hL : UnaryFn fun wire => L (pairFst wire) (pairSnd wire).length)
    (hR : UnaryFn fun wire => R (pairFst wire) (pairSnd wire).length) :
    (fun z => pieriTripleCode (M z) (L z) (R z)) ∈ FP := by
  have hM' := hM.comp pairFst_mem_FP
  have hL' := indexedUnary_lift hL
  have hR' := indexedUnary_lift hR
  have hn := pieriRank_unary hM
  have hu := pieriNaturalInitial_unary (L := fun wire => L (pairFst wire))
    (R := fun wire => R (pairFst wire)) hM' hL' hR' UnaryFn.index
  have hv := pieriNaturalColumn_unary (L := fun wire => L (pairFst wire))
    (R := fun wire => R (pairFst wire)) hM' hL' hR' UnaryFn.index
  have hw := pieriNaturalTarget_unary (L := fun wire => L (pairFst wire))
    (R := fun wire => R (pairFst wire)) hM' hL' hR' UnaryFn.index
  exact permutationCode_mem_FP hn (hu.add (UnaryFn.const 1))
    (hv.add (UnaryFn.const 1)) (hw.add (UnaryFn.const 1))

end Sandwich
