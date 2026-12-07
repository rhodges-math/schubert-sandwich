import SchubertSandwich.Permanents.ValiantBaseEntries
import SchubertSandwich.Permanents.SignedPermanentEncoding

/-! # Polynomial-time entries and marked edges of the clause graph -/

namespace Permanents

open Complexity LinearProgramming

private abbrev UnaryLabel (F : List Bool → ℕ → ℕ) : Prop :=
  UnaryFn (fun wire => F (pairFst wire) (pairSnd wire).length)

private abbrev SignWriter (S : List Bool → ℕ → Bool) : Prop :=
  (fun wire => [S (pairFst wire) (pairSnd wire).length]) ∈ FP

private theorem indexedInput_mem_FP {J : List Bool → ℕ} (hJ : UnaryFn J) :
    (fun z => pair z (List.replicate (J z) true)) ∈ FP :=
  mem_FP_pair id_mem_FP (hJ.replicate_mem_FP true)

private theorem labelAt_unary {L : List Bool → ℕ → ℕ} {J : List Bool → ℕ}
    (hL : UnaryLabel L) (hJ : UnaryFn J) : UnaryFn (fun z => L z (J z)) := by
  refine (hL.comp (indexedInput_mem_FP hJ)).of_eq fun z => ?_
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

private theorem signAt_fpPred {S : List Bool → ℕ → Bool} {J : List Bool → ℕ}
    (hS : SignWriter S) (hJ : UnaryFn J) : FPPred (fun z => S z (J z) = true) := by
  have hp := FPPred.getBit (mem_FP_comp (indexedInput_mem_FP hJ) hS) (UnaryFn.const 0)
  apply hp.of_iff
  intro z
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate,
    List.getElem?_cons_zero, Option.getD_some]

private theorem variableNextVertex_unary {V C M J : List Bool → ℕ} {L : List Bool → ℕ → ℕ}
    (hV : UnaryFn V) (hC : UnaryFn C) (hM : UnaryFn M) (hJ : UnaryFn J) (hL : UnaryLabel L) :
    UnaryFn (fun z => variableNextVertex (V z) (C z) (M z) (L z) (J z)) := by
  have hw := labelAt_unary hL hJ
  have hnext := nextFibreOccurrence_unary hM hw (hJ.add (UnaryFn.const 1)) hL
  exact UnaryFn.ite (FPPred.lt hnext hM) ((hV.add hC).add hnext) hw

private theorem clauseNextVertex_unary {V C M J : List Bool → ℕ} {L : List Bool → ℕ → ℕ}
    (hV : UnaryFn V) (hC : UnaryFn C) (hM : UnaryFn M) (hJ : UnaryFn J) (hL : UnaryLabel L) :
    UnaryFn (fun z => clauseNextVertex (V z) (C z) (M z) (L z) (J z)) := by
  have hw := labelAt_unary hL hJ
  have hnext := nextFibreOccurrence_unary hM hw (hJ.add (UnaryFn.const 1)) hL
  exact UnaryFn.ite (FPPred.lt hnext hM) (((hV.add hC).add hM).add hnext) (hV.add hw)

/-- The marked source vertex is computed in polynomial time in unary. -/
theorem clauseSource_unary {V C M J P : List Bool → ℕ} (hV : UnaryFn V) (hC : UnaryFn C)
    (hM : UnaryFn M) (hJ : UnaryFn J) (hP : UnaryFn P) :
    UnaryFn (fun z => clauseSource (V z) (C z) (M z) (J z) (P z)) :=
  UnaryFn.ite (FPPred.eq hP (UnaryFn.const 0)) ((hV.add hC).add hJ)
    (((hV.add hC).add hM).add hJ)

/-- The marked target vertex is computed in polynomial time in unary. -/
theorem clauseTarget_unary {V C M J P : List Bool → ℕ}
    {L : List Bool → ℕ → ℕ} {S : List Bool → ℕ → Bool}
    (hV : UnaryFn V) (hC : UnaryFn C) (hM : UnaryFn M) (hJ : UnaryFn J) (hP : UnaryFn P)
    (hL : UnaryLabel L) (hS : SignWriter S) :
    UnaryFn (fun z => clauseTarget (V z) (C z) (M z) (L z) (S z) (J z) (P z)) :=
  UnaryFn.ite (FPPred.eq hP (UnaryFn.const 0))
    (UnaryFn.ite (signAt_fpPred hS hJ) ((hV.add hC).add hJ)
      (variableNextVertex_unary hV hC hM hJ hL))
    (((hV.add hC).add hM).add hJ)

private theorem oneEdge_mem_FP {I J : List Bool → ℕ} (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun z => signedWeightWord 2 (if I z = J z then 1 else 0)) ∈ FP := by
  refine mem_FP_of_eq (FPPred.ite_mem_FP (FPPred.eq hI hJ)
    (constFn_mem_FP (signedWeightWord 2 1)) (constFn_mem_FP (signedWeightWord 2 0))) fun z => ?_
  split_ifs <;> rfl

private theorem edgeSum_mem_FP {I J K : List Bool → ℕ}
    (hI : UnaryFn I) (hJ : UnaryFn J) (hK : UnaryFn K) :
    (fun z => signedWeightWord 2 ((if I z = J z then 1 else 0) +
      (if I z = K z then 1 else 0))) ∈ FP := by
  refine mem_FP_of_eq
    (FPPred.ite_mem_FP (FPPred.eq hI hJ)
      (FPPred.ite_mem_FP (FPPred.eq hI hK) (constFn_mem_FP (signedWeightWord 2 2))
        (constFn_mem_FP (signedWeightWord 2 1)))
      (oneEdge_mem_FP hI hK)) fun z => ?_
  split_ifs <;> rfl

private theorem edgeDiff_mem_FP {I J K : List Bool → ℕ}
    (hI : UnaryFn I) (hJ : UnaryFn J) (hK : UnaryFn K) :
    (fun z => signedWeightWord 2 ((if I z = J z then 1 else 0) -
      (if I z = K z then 1 else 0))) ∈ FP := by
  refine mem_FP_of_eq
    (FPPred.ite_mem_FP (FPPred.eq hI hJ)
      (FPPred.ite_mem_FP (FPPred.eq hI hK) (constFn_mem_FP (signedWeightWord 2 0))
        (constFn_mem_FP (signedWeightWord 2 1)))
      (FPPred.ite_mem_FP (FPPred.eq hI hK) (constFn_mem_FP (signedWeightWord 2 (-1)))
        (constFn_mem_FP (signedWeightWord 2 0)))) fun z => ?_
  split_ifs <;> rfl

/-- An entry of the clause graph is computable as a fixed-width signed word in polynomial time. -/
theorem clauseBaseEntry_word_mem_FP {V C M I J : List Bool → ℕ}
    {var clause : List Bool → ℕ → ℕ} {sign : List Bool → ℕ → Bool}
    (hV : UnaryFn V) (hC : UnaryFn C) (hM : UnaryFn M) (hI : UnaryFn I) (hJ : UnaryFn J)
    (hv : UnaryLabel var) (hc : UnaryLabel clause) (hs : SignWriter sign) :
    (fun z => signedWeightWord 2
      (clauseBaseEntry (V z) (C z) (M z) (var z) (clause z) (sign z) (I z) (J z))) ∈ FP := by
  classical
  have hvc := hV.add hC
  have hvcm := hvc.add hM
  have hend := hvc.add ((UnaryFn.const 2).mul hM)
  have hvarFirst := nextFibreOccurrence_unary hM hJ (UnaryFn.const 0) hv
  have hclauseFirst := nextFibreOccurrence_unary hM (hJ.sub hV) (UnaryFn.const 0) hc
  have hfirstV := UnaryFn.ite (FPPred.lt hvarFirst hM) (hvc.add hvarFirst) hJ
  have hfirstC := UnaryFn.ite (FPPred.lt hclauseFirst hM) (hvcm.add hclauseFirst) hJ
  have hvarIndex := hJ.sub hvc
  have hclauseIndex := hJ.sub hvcm
  have hnextV := variableNextVertex_unary hV hC hM hvarIndex hv
  have hnextC := clauseNextVertex_unary hV hC hM hclauseIndex hc
  have hbranchV := FPPred.ite_mem_FP (signAt_fpPred hs hvarIndex)
    (oneEdge_mem_FP hI hnextV) (oneEdge_mem_FP hI hJ)
  refine mem_FP_of_eq (FPPred.ite_mem_FP (FPPred.lt hJ hV)
    (edgeSum_mem_FP hI hJ hfirstV) (FPPred.ite_mem_FP (FPPred.lt hJ hvc)
    (edgeDiff_mem_FP hI hJ hfirstC) (FPPred.ite_mem_FP (FPPred.lt hJ hvcm) hbranchV
    (FPPred.ite_mem_FP (FPPred.lt hJ hend) (edgeSum_mem_FP hI hJ hnextC)
      (constFn_mem_FP (signedWeightWord 2 0)))))) fun z => ?_
  unfold clauseBaseEntry
  dsimp only
  split_ifs <;> rfl

end Permanents
