import SchubertSandwich.Paper.RestrictedPathSimulation

/-! # The restricted Schubert path verifier

Active cuts accept exactly a sorted crossing transposition that raises length by one.
Inactive cuts require their two fields to be zero. The final vector must equal the
third input permutation.
-/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming
open scoped Classical

/-- An active cut must raise inversion length, and an inactive cut must have zero fields. -/
def pathSlotCheck (z witness : List Bool) (j : ℕ) : Prop :=
  let n := inputDimension z
  let p := pathEndpoint n witness j 0
  let q := pathEndpoint n witness j 1
  if pathCutDescent z j then
    p < q ∧ q < n ∧ p ≤ j ∧ j < q ∧
      pathInversionCount n (pathState z witness (j + 1)) =
        pathInversionCount n (pathState z witness j) + 1
  else p = 0 ∧ q = 0

private theorem pathSlotCheck_fpPred :
    FPPred (fun a => pathSlotCheck (pairFst (pairFst a)) (pairSnd (pairFst a))
      (pairSnd a).length) := by
  have hZ := ctx₂_mem_FP
  have hB := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hn := inputDimension_unary hZ
  have hj := UnaryFn.index
  have hp := pathEndpoint_unary hn hB hj (UnaryFn.const 0)
  have hq := pathEndpoint_unary hn hB hj (UnaryFn.const 1)
  have hprev := pathInversionCount_unary hn (pathState_mem_FP hZ hB hj)
  have hnext := pathInversionCount_unary hn (pathState_mem_FP hZ hB (hj.add (UnaryFn.const 1)))
  have hstep := (FPPred.lt hp hq).and ((FPPred.lt hq hn).and ((FPPred.le hp hj).and
    ((FPPred.lt hj hq).and (FPPred.eq hnext (hprev.add (UnaryFn.const 1))))))
  have hzero := (FPPred.eq hp (UnaryFn.const 0)).and (FPPred.eq hq (UnaryFn.const 0))
  have hdescent := pathCutDescent_fpPred hZ hj
  apply ((hdescent.and hstep).or (hdescent.not.and hzero)).of_iff
  intro a
  by_cases h : pathCutDescent (pairFst (pairFst a)) (pairSnd a).length
  · simp only [pathSlotCheck, h, true_and, not_true_eq_false, false_and, or_false,
      ite_true, Function.comp_apply]
  · simp only [pathSlotCheck, h, false_and, false_or, not_false_eq_true, true_and, ite_false,
      Function.comp_apply]

/-- The exact number of witness bits for a validated internal triple. -/
def pathWitnessLength (z : List Bool) : ℕ :=
  2 * (inputDimension z - 1) * inputDimension z

private theorem pathWitnessLength_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun x => pathWitnessLength (Z x)) :=
  ((UnaryFn.const 2).mul ((inputDimension_unary hZ).sub (UnaryFn.const 1))).mul
    (inputDimension_unary hZ)

/-- The raw path witness has the right length, checks every slot and reaches the target. -/
def restrictedPathCheck (z witness : List Bool) : Prop :=
  witness.length = pathWitnessLength z ∧
    pathState z witness (inputDimension z - 1) = pathInputWords z 2 ∧
    ∀ j < inputDimension z - 1, pathSlotCheck z witness j

/-- The exact fixed-slot path condition is decidable in polynomial time. -/
theorem restrictedPathCheck_fpPred :
    FPPred (fun a => restrictedPathCheck (pairFst a) (pairSnd a)) := by
  have hn := inputDimension_unary pairFst_mem_FP
  have hk := hn.sub (UnaryFn.const 1)
  have hlength := FPPred.eq (UnaryFn.length pairSnd_mem_FP)
    (pathWitnessLength_unary pairFst_mem_FP)
  have hend := FPPred.eqString (pathState_mem_FP pairFst_mem_FP pairSnd_mem_FP hk)
    (pathInputWords_mem_FP pairFst_mem_FP (UnaryFn.const 2))
  have hall := FPPred.forall_lt hk pathSlotCheck_fpPred
  refine (hlength.and (hend.and hall)).of_iff fun a => ?_
  simp only [restrictedPathCheck, pairFst_pair, pairSnd_pair, List.length_replicate]

end Sandwich
