import SchubertSandwich.Paper.ConditionalShiftEarlier
import SchubertSandwich.Paper.ConditionalShiftTargetWords
import SchubertSandwich.RelativizedClasses.DecisionBridge

/-! # Verify the first certificate at a shifted dyadic cube -/

noncomputable section

namespace Sandwich

open Complexity Encodings CompactIncidence

/-- The witness length determined by the rank and the encoded target radius. -/
def shiftedTargetVerifierLength (query : List Bool) : ℕ :=
  let d := coordinateDimension (inputDimension (pairFst query))
  shiftedCubeWitnessLength d (shiftedMeshExponentOfCode d (pairSnd query))

/-- Both components of the prescribed witness length are polynomial-time in unary. -/
theorem shiftedTargetVerifierLength_unary : UnaryFn shiftedTargetVerifierLength := by
  have hd := coordinateDimension_unary (inputDimension_unary pairFst_mem_FP)
  exact shiftedCubeWitnessLength_unary hd (shiftedMeshExponent_unary hd pairSnd_mem_FP)

/-- A witness is accepted precisely when its cube certifies and none of the
located earlier cubes certifies the same preimage. -/
def shiftedTargetVerifier (code : List Bool) : Prop :=
  let z := pairFst (pairFst code)
  let C := pairSnd (pairFst code)
  let n := inputDimension z
  let d := coordinateDimension n
  let p := shiftedMeshExponentOfCode d C
  let T := shiftedRationalTarget d C
  let bits := pairSnd code
  ValidPermutationTriple z ∧ inputIsBalanced z ∧ 2 ≤ n ∧
    validShiftedCubeWitness d p (n * (n - 1)) bits ∧ shiftedCubeLowerTest z p T bits ∧
    ∀ k < fixedFieldValue (shiftedGridBits d) bits 0, ¬ shiftedEarlierTest z p T bits k

/-- The verifier makes at most one exact cube test per earlier shift. -/
theorem shiftedTargetVerifier_fpPred : FPPred shiftedTargetVerifier := by
  have hZ : (fun x => pairFst (pairFst x)) ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hC : (fun x => pairSnd (pairFst x)) ∈ FP := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hRank := inputDimension_unary hZ
  have hd := coordinateDimension_unary hRank
  have hp := shiftedMeshExponent_unary hd hC
  have hT := shiftedRationalTarget_mem_FP hd hC
  have hr := hRank.mul (hRank.sub (UnaryFn.const 1))
  have hvalid := shiftedCubeWitnessValid_fpPred hd hp hr pairSnd_mem_FP
  have hTest := shiftedCubeLowerTest_fpPred hZ hT pairSnd_mem_FP hp
  have hshift := shiftedCubeWitnessShift_unary hd pairSnd_mem_FP
  have hEarlier := shiftedEarlierTest_fpPred (mem_FP_comp pairFst_mem_FP hZ)
    (mem_FP_comp pairFst_mem_FP hT) (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
    hp.lift UnaryFn.index
  have hScan := FPPred.forall_lt hshift hEarlier.not
  refine ((validPermutationTriple_fpPred.comp hZ).and
    ((inputIsBalanced_fpPred.comp hZ).and
      ((FPPred.le (UnaryFn.const 2) hRank).and (hvalid.and (hTest.and hScan))))).of_iff fun x => ?_
  simp only [shiftedTargetVerifier, pairFst_pair, pairSnd_pair, List.length_replicate,
    Function.comp_apply]

/-- The verifier rejects any witness that does not have its prescribed length. -/
theorem shiftedTargetVerifier_length {query bits : List Bool}
    (h : shiftedTargetVerifier (pair query bits)) :
    bits.length = shiftedTargetVerifierLength query := by
  simp only [shiftedTargetVerifier, pairFst_pair, pairSnd_pair] at h
  exact h.2.2.2.1.1

end Sandwich
