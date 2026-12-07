import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.DerivativeReader
import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.SlotAddresses
import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.Formula
import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabAtomWorker

/-! # Route coefficients in the enlarged degree-two formula -/

noncomputable section

namespace Sandwich

open Complexity RelativizedClasses

attribute [local irreducible] chartPacketDifferential targetMachineChartSource
    targetMachineGateTable
  targetSlabChart targetSlabGates targetSlabSource targetSlabSlotWord targetSlabBitWord
  targetSlabAtomWorker

private def slotRequestFree (x : List Bool) : ℕ :=
  chartPacketFreeCount (targetSlabChart (pairFst x))

private def slotRequestGates (x : List Bool) : ℕ :=
  (pairFst (targetSlabGates (pairFst x))).length

private def slotRequestDim (x : List Bool) : ℕ :=
  targetMachineDimension (targetSlabSource (pairFst x))

private def slotRequestVars (x : List Bool) : ℕ :=
  slotRequestFree x + (slotRequestDim x + slotRequestDim x) + slotRequestGates x

private def slotRequestIndex (x : List Bool) : ℕ :=
  Nat.fromBitsLE (targetSlabSlotWord (pairFst x))

private theorem slotRequestFree_unary : UnaryFn slotRequestFree :=
  chartPacketFreeCount_unary.comp (mem_FP_comp (f := pairFst) (g := targetSlabChart)
    pairFst_mem_FP targetSlabChart_mem_FP)

private theorem slotRequestGates_unary : UnaryFn slotRequestGates :=
  UnaryFn.length (mem_FP_comp (g := pairFst)
    (mem_FP_comp (f := pairFst) (g := targetSlabGates) pairFst_mem_FP targetSlabGates_mem_FP)
    pairFst_mem_FP)

private theorem slotRequestDim_unary : UnaryFn slotRequestDim :=
  targetMachineDimension_unary.comp (mem_FP_comp (f := pairFst) (g := targetSlabSource)
    pairFst_mem_FP targetSlabSource_mem_FP)

private theorem slotRequestVars_unary : UnaryFn slotRequestVars :=
  (slotRequestFree_unary.add (slotRequestDim_unary.add slotRequestDim_unary)).add
    slotRequestGates_unary

/-- Replace the slot field, preserving the callbacks' source and record context. -/
def slabRequestWithSlot (x : List Bool) (slot : List Bool) : List Bool :=
  pair (pair (pairFst (pairFst x)) (pair slot (targetSlabBitWord (pairFst x)))) (pairSnd x)

private theorem slabRequestWithSlot_mem_FP {S : List Bool → List Bool} (hs : S ∈ FP) :
    (fun x => slabRequestWithSlot x (S x)) ∈ FP :=
  mem_FP_pair (mem_FP_pair (mem_FP_comp (f := pairFst) (g := pairFst)
    pairFst_mem_FP pairFst_mem_FP) (mem_FP_pair hs
      (mem_FP_comp (f := pairFst) (g := targetSlabBitWord) pairFst_mem_FP
        targetSlabBitWord_mem_FP)))
    pairSnd_mem_FP

/-- Transported atoms either read an old slot or return the bit of zero. -/
def retainedSlabAtomWorker (degree : ℕ) (sign digit : List Bool → List Bool)
    (x : List Bool) : List Bool :=
  let a := slotRequestVars x
  let f := slotRequestFree x
  let s := slotRequestIndex x
  if squaredSlabSlotRetained a f s then
    targetSlabAtomWorker degree sign digit (slabRequestWithSlot x (squaredSlabSlotContract
      a f s).bits)
  else [false, false]

private theorem retainedSlabAtomWorker_mem_FP (degree : ℕ) {Sign Digit : List Bool → List Bool}
    (hs : Sign ∈ FP) (hd : Digit ∈ FP) : retainedSlabAtomWorker degree Sign Digit ∈ FP := by
  have hslot := mem_FP_comp (f := pairFst) (g := targetSlabSlotWord)
    pairFst_mem_FP targetSlabSlotWord_mem_FP
  have hnum : (fun x => (slotRequestIndex x).bits) ∈ FP := by
    exact mem_FP_of_eq (binaryAddressAdd_mem_FP hslot (constFn_mem_FP [])) fun _ => rfl
  have hret := squaredSlabSlotRetained_fpPred slotRequestVars_unary slotRequestFree_unary hnum
  have hslot' := squaredSlabSlotContract_bits_mem_FP slotRequestVars_unary slotRequestFree_unary
    hnum
  exact FPPred.ite_mem_FP hret
    (mem_FP_comp (g := targetSlabAtomWorker degree Sign Digit)
      (slabRequestWithSlot_mem_FP hslot') (targetSlabAtomWorker_mem_FP degree hs hd))
    (constFn_mem_FP _)

end Sandwich
