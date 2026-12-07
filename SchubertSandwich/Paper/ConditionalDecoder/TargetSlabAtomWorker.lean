import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabDerivativeBranches
import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabBinBranch
import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabOffPivotBranch

/-! # Dispatch the computed slab coefficient machine by its encoded atom ordinal -/

noncomputable section

namespace Sandwich

attribute [local irreducible] chartPacketDifferential targetMachineChartSource

open Complexity Encodings RelativizedClasses

/-- The input atom ordinal determines one of the seven coefficient subprograms. -/
def targetSlabAtomWorker (degree : ℕ) (sign digit : List Bool → List Bool) (x : List Bool)
    : List Bool :=
  let request := pairFst x
  let source := targetSlabSource request
  let free := chartPacketFreeCount (targetSlabChart request)
  let gates := (pairFst (targetSlabGates request)).length
  let d := targetMachineDimension source
  let code := (slabAtomAddress free gates d (Nat.fromBitsLE (pairSnd x))).code
  let pass := fun C (word : List Bool) => C (pair request word)
  resolveSlabAtomWord (pass targetSlabGateBranch) (pass (targetSlabMaximumBranch degree))
    (pass (targetSlabOffPivotBranch degree sign digit)) (pass (targetSlabBoxBranch degree))
    (pass (targetSlabDerivativeBranch degree)) (pass (targetSlabBinBranch degree))
    (pass (targetSlabEndpointBranch degree)) code

private def atomBranchPacket (x : List Bool) : List Bool :=
  pair (pairFst (pairFst x)) (pairSnd x)

private theorem atomBranchPacket_mem_FP : atomBranchPacket ∈ FP :=
  mem_FP_pair (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) pairSnd_mem_FP

/-- One computed literal step has polynomial-time dispatch, even on an out-of-range ordinal. -/
theorem targetSlabAtomWorker_mem_FP (degree : ℕ) {Sign Digit : List Bool → List Bool}
    (hs : Sign ∈ FP) (hd : Digit ∈ FP) : targetSlabAtomWorker degree Sign Digit ∈ FP := by
  have chart := mem_FP_comp pairFst_mem_FP targetSlabChart_mem_FP
  have gate := mem_FP_comp pairFst_mem_FP targetSlabGates_mem_FP
  have src := mem_FP_comp pairFst_mem_FP targetSlabSource_mem_FP
  have free := bits_mem_FP (chartPacketFreeCount_unary.comp chart)
  have gates := bits_mem_FP (UnaryFn.length (mem_FP_comp gate pairFst_mem_FP))
  have d := bits_mem_FP (targetMachineDimension_unary.comp src)
  have atom := slabAtomAddressCode_mem_FP free gates d pairSnd_mem_FP
  have h (C : List Bool → List Bool) (hc : C ∈ FP) :
      (fun x => C (atomBranchPacket x)) ∈ FP := mem_FP_comp atomBranchPacket_mem_FP hc
  have result := resolveSlabAtomWord_mem_FP
    (h _ targetSlabGateBranch_mem_FP) (h _ (targetSlabMaximumBranch_mem_FP degree))
    (h _ (targetSlabOffPivotBranch_mem_FP degree hs hd)) (h _ (targetSlabBoxBranch_mem_FP degree))
    (h _ (targetSlabDerivativeBranch_mem_FP degree)) (h _ (targetSlabBinBranch_mem_FP degree))
    (h _ (targetSlabEndpointBranch_mem_FP degree)) atom
  unfold targetSlabAtomWorker
  simpa only [atomBranchPacket, pairFst_pair, pairSnd_pair, Nat.fromBitsLE_bits,
    Function.comp_apply] using result

end Sandwich
