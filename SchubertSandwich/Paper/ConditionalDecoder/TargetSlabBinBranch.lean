import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabBasicBranches

/-! # The three bin inequalities, with binary exponents -/

noncomputable section

namespace Sandwich

attribute [local irreducible] chartPacketDifferential targetMachineChartSource

open Complexity Encodings RelativizedClasses

/-- Compare the normal or slack coordinate with the selected bin boundary. -/
def targetSlabBinBranch (degree : ℕ) (x : List Bool) : List Bool :=
  let request := pairFst x
  let source := targetSlabBranchSource x
  let payload := pairSnd x
  let d := targetSlabBranchDimension x
  let f := targetSlabBranchFree x
  let i := targetSlabUnaryAddress d (pairFst payload)
  let test := targetSlabUnaryAddress 3 (pairSnd payload)
  let m := Nat.fromBitsLE (targetMachineBinAt source i)
  let L := Nat.fromBitsLE (targetMachineLengthWord source)
  let exp := if test = 0 then 2 * (m + 1) else if test = 1 then 2 * m else 0
  let w := 3 ^ (if test = 2 then f + (d + i) else f + i)
  let code := slabBinWord (Nat.fromBitsLE (targetSlabSlotWord request)) (w + w)
    (targetSlabShiftAt degree source exp) (targetSlabShiftAt degree source 0)
    (decide (test = 0)) (decide (¬m < targetRadiusExponent d L))
  staticSlabCoefficientReply code (targetSlabBitWord request)

private theorem targetBinExponent_bits_mem_FP {T : List Bool → ℕ} {M : List Bool → List Bool}
    (ht : UnaryFn T) (hm : M ∈ FP) :
    (fun x => (if T x = 0 then 2 * (Nat.fromBitsLE (M x) + 1)
      else if T x = 1 then 2 * Nat.fromBitsLE (M x) else 0).bits) ∈ FP := by
  have h0 := FPPred.eq ht (UnaryFn.const 0)
  have h1 := FPPred.eq ht (UnaryFn.const 1)
  have two := constFn_mem_FP (2 : ℕ).bits
  have lower := binaryAddressMul_mem_FP two (binaryAddressAdd_mem_FP hm (constFn_mem_FP [true]))
  have upper := binaryAddressMul_mem_FP two hm
  have result := FPPred.ite_mem_FP h0 lower (FPPred.ite_mem_FP h1 upper (constFn_mem_FP
    (0 : ℕ).bits))
  refine mem_FP_of_eq result fun x => ?_
  by_cases h : T x = 0
  · simp only [h, ite_true, Nat.fromBitsLE_bits, show Nat.fromBitsLE [true] = 1 from rfl]
  · by_cases k : T x = 1 <;> simp only [h, k, Nat.one_ne_zero, ite_true, ite_false,
      Nat.fromBitsLE_bits]

/-- Both the slot and the possibly large bin endpoint are handled by compact binary arithmetic. -/
theorem targetSlabBinBranch_mem_FP (degree : ℕ) : targetSlabBinBranch degree ∈ FP := by
  have D := targetSlabBranchDimension_unary
  have F := targetSlabBranchFree_unary
  have I := targetSlabUnaryAddress_unary D (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)
  have test := targetSlabUnaryAddress_unary (UnaryFn.const 3) (mem_FP_comp pairSnd_mem_FP
    pairSnd_mem_FP)
  have bin := targetMachineBinAt_mem_FP targetSlabBranchSource_mem_FP I
  have L := mem_FP_comp targetSlabBranchSource_mem_FP targetMachineLengthWord_mem_FP
  have radius := targetRadiusExponent_bits_mem_FP (bits_mem_FP D) L
  have empty := (binaryAddressLt_fpPred bin radius).not
  have exp := targetBinExponent_bits_mem_FP test bin
  have shift := targetSlabShiftAt_bits_mem_FP degree targetSlabBranchSource_mem_FP exp
  have full := targetSlabShiftAt_bits_mem_FP degree targetSlabBranchSource_mem_FP
    (constFn_mem_FP [])
  have slack := FPPred.eq test (UnaryFn.const 2)
  have lower := FPPred.eq test (UnaryFn.const 0)
  have coeff := slabBinBranch_mem_FP F D I targetSlabBranchSlot_mem_FP shift full slack lower empty
  have res := staticSlabCoefficientReply_mem_FP coeff targetSlabBranchBit_mem_FP
  unfold targetSlabBinBranch
  simpa only [Function.comp_apply, Nat.fromBitsLE_bits, show Nat.fromBitsLE [] = 0 from rfl]
    using res

end Sandwich
