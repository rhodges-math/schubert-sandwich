import SchubertSandwich.Paper.ConditionalDecoder.TargetPhysicalPrefix
import SchubertSandwich.Paper.ConditionalDecoder.TargetMachineLookup
import SchubertSandwich.Paper.ConditionalDecoder.ChartPhysicalInputs
import SchubertSandwich.Paper.ConditionalDecoder.SlabShapeWords
import SchubertSandwich.Paper.ConditionalDecoder.SlabShiftWords
import SchubertSandwich.Paper.ConditionalDecoder.QEShapeStrideWords
import SchubertSandwich.Paper.ConditionalDecoder.SlabAtomAddressWords

/-! # The small record fields of an indexed slab coefficient request -/

noncomputable section

namespace Sandwich

open Complexity Encodings RelativizedClasses

/-- Coefficient fields keep their binary addresses alongside the same physical prefix. -/
def targetSlabRequest (source : List Bool) (start pivot slot bit : ℕ) : List Bool :=
  pair (pair source (pair start.bits pivot.bits)) (pair slot.bits bit.bits)

/-- The request reads the physical fixed prefix. -/
def targetSlabSource (x : List Bool) : List Bool := pairFst (pairFst x)

/-- The current record start remains a binary word. -/
def targetSlabStartWord (x : List Bool) : List Bool := pairFst (pairSnd (pairFst x))

/-- The bounded pivot is selected by the deterministic score scan. -/
def targetSlabPivotWord (x : List Bool) : List Bool := pairSnd (pairSnd (pairFst x))

/-- A coefficient slot is its ternary monomial address. -/
def targetSlabSlotWord (x : List Bool) : List Bool := pairFst (pairSnd x)

/-- One bit is requested in the encoded signed coefficient. -/
def targetSlabBitWord (x : List Bool) : List Bool := pairSnd (pairSnd x)

/-- The source read extracts two delimited fields. -/
theorem targetSlabSource_mem_FP : targetSlabSource ∈ FP :=
  mem_FP_comp pairFst_mem_FP pairFst_mem_FP

/-- The record start is a short projection of the indexed request. -/
theorem targetSlabStartWord_mem_FP : targetSlabStartWord ∈ FP :=
  mem_FP_comp (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairFst_mem_FP

/-- The pivot is read by the same projection with the other terminal tag. -/
theorem targetSlabPivotWord_mem_FP : targetSlabPivotWord ∈ FP :=
  mem_FP_comp (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairSnd_mem_FP

/-- The signed coefficient's slot is read in polynomial time. -/
theorem targetSlabSlotWord_mem_FP : targetSlabSlotWord ∈ FP :=
  mem_FP_comp pairSnd_mem_FP pairFst_mem_FP

/-- The coefficient bit number is read in polynomial time. -/
theorem targetSlabBitWord_mem_FP : targetSlabBitWord ∈ FP :=
  mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP

/-- Code fields agree exactly with the ordinal and width quantities of the symbolic request. -/
theorem targetSlabRequest_fields (source : List Bool) (start pivot slot bit : ℕ) :
    let x := targetSlabRequest source start pivot slot bit
    targetSlabSource x = source ∧ targetSlabStartWord x = start.bits ∧ targetSlabPivotWord x
      = pivot.bits ∧
      targetSlabSlotWord x = slot.bits ∧ targetSlabBitWord x = bit.bits := by
  simp [targetSlabRequest, targetSlabSource, targetSlabStartWord, targetSlabPivotWord,
    targetSlabSlotWord, targetSlabBitWord]

end Sandwich
