import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabBasicBranches

/-! # The derivative row and final output clauses of the indexed slab -/

noncomputable section

namespace Sandwich

attribute [local irreducible] chartPacketDifferential targetMachineChartSource

open Complexity Encodings RelativizedClasses

private theorem slabSourceRadiusShift_mem_FP (degree : ℕ) :
    (fun x => (targetSlabShiftAt degree (targetSlabBranchSource x)
      (targetRadiusExponent (targetSlabBranchDimension x)
        (Nat.fromBitsLE (targetMachineLengthWord (targetSlabBranchSource x))))).bits) ∈ FP := by
  have D := bits_mem_FP targetSlabBranchDimension_unary
  have L := mem_FP_comp targetSlabBranchSource_mem_FP targetMachineLengthWord_mem_FP
  have exp := targetRadiusExponent_bits_mem_FP D L
  simpa only [Nat.fromBitsLE_bits, Function.comp_apply] using targetSlabShiftAt_bits_mem_FP degree
    targetSlabBranchSource_mem_FP exp

/-- The derivative atom reads one free direction and the published derivative entries. -/
def targetSlabDerivativeBranch (degree : ℕ) (x : List Bool) : List Bool :=
  let request := pairFst x
  let source := targetSlabBranchSource x
  let payload := pairSnd x
  let d := targetSlabBranchDimension x
  let f := targetSlabBranchFree x
  let j := targetSlabUnaryAddress f (payload.drop 1)
  let slot := Nat.fromBitsLE (targetSlabSlotWord request)
  let K := targetRadiusExponent d (Nat.fromBitsLE (targetMachineLengthWord source))
  let count := slabRowMultiplicity d slot (fun i => 3 ^ (f + i))
    (fun i => 3 ^ (f + (d + d) + targetMachineDerivativeGate source i j))
  let code := slabRowCoefficientWord slot d count (targetSlabShiftAt degree source K)
    (targetSlabShiftAt degree source 0) (payload[0]?.getD false)
  staticSlabCoefficientReply code (targetSlabBitWord request)

/-- Each signed derivative coefficient is one polynomial-time bounded count. -/
theorem targetSlabDerivativeBranch_mem_FP (degree : ℕ) : targetSlabDerivativeBranch degree
    ∈ FP := by
  have pp := drop_mem_FP pairSnd_mem_FP (UnaryFn.const 1)
  have j := targetSlabUnaryAddress_unary targetSlabBranchFree_unary pp
  have full := targetSlabShiftAt_bits_mem_FP degree targetSlabBranchSource_mem_FP
    (constFn_mem_FP [])
  have upper := FPPred.getBit pairSnd_mem_FP (UnaryFn.const 0)
  let G x i := targetMachineDerivativeGate (targetSlabBranchSource x) i
    (targetSlabUnaryAddress (targetSlabBranchFree x) ((pairSnd x).drop 1))
  have derivative : UnaryFn (fun x => G (pairFst x) (pairSnd x).length) :=
    targetMachineDerivativeGate_unary (mem_FP_comp (f := pairFst) (g := targetSlabBranchSource)
      pairFst_mem_FP targetSlabBranchSource_mem_FP)
      (UnaryFn.length pairSnd_mem_FP) (j.comp pairFst_mem_FP)
  have coeff := slabDerivativeBranch_mem_FP (G := G) targetSlabBranchFree_unary
    targetSlabBranchDimension_unary
    targetSlabBranchSlot_mem_FP (slabSourceRadiusShift_mem_FP degree) full derivative upper
  have out := staticSlabCoefficientReply_mem_FP coeff targetSlabBranchBit_mem_FP
  unfold targetSlabDerivativeBranch
  simpa only [Function.comp_apply, G, Nat.fromBitsLE_bits, Bool.decide_eq_true,
    show Nat.fromBitsLE [] = 0 from rfl] using out

/-- The final coordinate uses the pivot's output, slack and new free variable. -/
def targetSlabEndpointBranch (degree : ℕ) (x : List Bool) : List Bool :=
  let request := pairFst x
  let source := targetSlabBranchSource x
  let f := targetSlabBranchFree x
  let d := targetSlabBranchDimension x
  let g := (pairFst (targetSlabGates request)).length
  let i := targetSlabUnaryAddress d (targetSlabPivotWord request)
  let slot := Nat.fromBitsLE (targetSlabSlotWord request)
  let K := targetRadiusExponent d (Nat.fromBitsLE (targetMachineLengthWord source))
  let code := slabEndpointWord slot (3 ^ (f + (d + d) + targetMachineOutputGate source i))
    (3 ^ (f + (d + i))) (3 ^ (f + (d + d) + g))
    (targetSlabShiftAt degree source 0) (targetSlabShiftAt degree source K)
  staticSlabCoefficientReply code (targetSlabBitWord request)

/-- The endpoint's three gate addresses and both shifts are computed in FP. -/
theorem targetSlabEndpointBranch_mem_FP (degree : ℕ) : targetSlabEndpointBranch degree ∈ FP := by
  have table : (targetSlabGates ∘ pairFst) ∈ FP :=
    mem_FP_comp (f := pairFst) (g := targetSlabGates) pairFst_mem_FP targetSlabGates_mem_FP
  have gate := UnaryFn.length (mem_FP_comp (f := targetSlabGates ∘ pairFst) (g := pairFst) table
    pairFst_mem_FP)
  have p := targetSlabUnaryAddress_unary targetSlabBranchDimension_unary
    (mem_FP_comp (f := pairFst) (g := targetSlabPivotWord) pairFst_mem_FP
      targetSlabPivotWord_mem_FP)
  have o := targetMachineOutputGate_unary targetSlabBranchSource_mem_FP p
  have full := targetSlabShiftAt_bits_mem_FP degree targetSlabBranchSource_mem_FP
    (constFn_mem_FP [])
  have coeff := slabEndpointBranch_mem_FP targetSlabBranchFree_unary targetSlabBranchDimension_unary
    gate o p
    targetSlabBranchSlot_mem_FP full (slabSourceRadiusShift_mem_FP degree)
  have result := staticSlabCoefficientReply_mem_FP coeff targetSlabBranchBit_mem_FP
  unfold targetSlabEndpointBranch
  simpa only [Function.comp_apply, Nat.fromBitsLE_bits, show Nat.fromBitsLE [] = 0 from rfl]
    using result

end Sandwich
