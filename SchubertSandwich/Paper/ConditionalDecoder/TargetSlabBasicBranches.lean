import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabPhysicalFields
import SchubertSandwich.Paper.ConditionalDecoder.SlabPackedStaticCode
import SchubertSandwich.Paper.ConditionalDecoder.SlabPrefixWord
import SchubertSandwich.Paper.ConditionalDecoder.SlabAtomRouter

/-! # Gate relations, maximum equations and box inequalities in the indexed machine -/

noncomputable section

namespace Sandwich

attribute [local irreducible] chartPacketDifferential targetMachineChartSource

open Complexity Encodings RelativizedClasses

/-- A branch receives its selected atom payload next to the unchanged coefficient request. -/
def targetSlabBranchSource (x : List Bool) : List Bool := targetSlabSource (pairFst x)

/-- The branch's source is another fixed combination of packet delimiters. -/
theorem targetSlabBranchSource_mem_FP : targetSlabBranchSource ∈ FP :=
  mem_FP_comp pairFst_mem_FP targetSlabSource_mem_FP

/-- The slot is unchanged by the atom tag dispatch. -/
theorem targetSlabBranchSlot_mem_FP : (fun x => targetSlabSlotWord (pairFst x)) ∈ FP :=
  mem_FP_comp (f := pairFst) (g := targetSlabSlotWord) pairFst_mem_FP targetSlabSlotWord_mem_FP

/-- A branch produces its literal or child packet for the inherited bit address. -/
theorem targetSlabBranchBit_mem_FP : (fun x => targetSlabBitWord (pairFst x)) ∈ FP :=
  mem_FP_comp (f := pairFst) (g := targetSlabBitWord) pairFst_mem_FP targetSlabBitWord_mem_FP

/-- The first three arithmetic fields of a branch are short unary counts. -/
def targetSlabBranchFree (x : List Bool) : ℕ :=
  chartPacketFreeCount (targetMachineChartSource (targetSlabBranchSource x))

/-- The number of free variables in the selected branch has unary polynomial output. -/
theorem targetSlabBranchFree_unary : UnaryFn targetSlabBranchFree :=
  chartPacketFreeCount_unary.comp (mem_FP_comp targetSlabBranchSource_mem_FP
    targetMachineChartSource_mem_FP)

/-- The given target dimension also counts each normal vector coordinate. -/
def targetSlabBranchDimension (x : List Bool) : ℕ := targetMachineDimension
    (targetSlabBranchSource x)

/-- The dimension of the selected branch has unary polynomial output. -/
theorem targetSlabBranchDimension_unary : UnaryFn targetSlabBranchDimension :=
  targetMachineDimension_unary.comp targetSlabBranchSource_mem_FP

/-- Resolve a gate relation from its stored exact arithmetic descriptor. -/
def targetSlabGateBranch (x : List Bool) : List Bool :=
  let request := pairFst x
  let gates := targetSlabGates request
  let g := (pairFst gates).length
  let f := targetSlabBranchFree x
  let d := targetSlabBranchDimension x
  let i := targetSlabUnaryAddress g (pairSnd x)
  let word := slabGateCoefficientWord f d (f + (d + d) + g) i
    (Nat.fromBitsLE (targetSlabSlotWord request)) (chartGateAtAddress gates (pairSnd x))
  staticSlabCoefficientReply word (targetSlabBitWord request)

/-- Gate coefficients are read by the short gate template and a saturated descriptor lookup. -/
theorem targetSlabGateBranch_mem_FP : targetSlabGateBranch ∈ FP := by
  have table := mem_FP_comp pairFst_mem_FP targetSlabGates_mem_FP
  have gates := UnaryFn.length (mem_FP_comp table pairFst_mem_FP)
  have free := targetSlabBranchFree_unary
  have d := targetSlabBranchDimension_unary
  have count := (free.add (d.add d)).add gates
  have i := targetSlabUnaryAddress_unary gates pairSnd_mem_FP
  have gate := chartGateAtAddress_mem_FP table pairSnd_mem_FP
  have coeff := slabGateCoefficientWord_mem_FP free d count (bits_mem_FP i)
    targetSlabBranchSlot_mem_FP gate
  have result := staticSlabCoefficientReply_mem_FP coeff targetSlabBranchBit_mem_FP
  unfold targetSlabGateBranch
  simpa only [Function.comp_apply, Nat.fromBitsLE_bits] using result

/-- Resolve the signed unit maximum equation using the normal coordinate in the payload. -/
def targetSlabMaximumBranch (degree : ℕ) (x : List Bool) : List Bool :=
  let request := pairFst x
  let payload := pairSnd x
  let i := targetSlabUnaryAddress (targetSlabBranchDimension x) (payload.drop 1)
  let full := targetSlabShiftAt degree (targetSlabBranchSource x) 0
  let code := slabMaximumWord (Nat.fromBitsLE (targetSlabSlotWord request)) (3 ^
    (targetSlabBranchFree x + i))
    full (payload[0]?.getD false)
  staticSlabCoefficientReply code (targetSlabBitWord request)

/-- The maximum equation bit is written without evaluating the chart. -/
theorem targetSlabMaximumBranch_mem_FP (degree : ℕ) : targetSlabMaximumBranch degree ∈ FP := by
  have pp := drop_mem_FP pairSnd_mem_FP (UnaryFn.const 1)
  have i := targetSlabUnaryAddress_unary targetSlabBranchDimension_unary pp
  have sign := FPPred.getBit pairSnd_mem_FP (UnaryFn.const 0)
  have full := targetSlabShiftAt_bits_mem_FP degree targetSlabBranchSource_mem_FP
    (constFn_mem_FP [])
  have h := slabMaximumBranch_mem_FP targetSlabBranchFree_unary i targetSlabBranchSlot_mem_FP
    full sign
  have hh := staticSlabCoefficientReply_mem_FP h targetSlabBranchBit_mem_FP
  unfold targetSlabMaximumBranch
  simpa only [Function.comp_apply, Nat.fromBitsLE_bits, show Nat.fromBitsLE [] = 0 from rfl,
    Bool.decide_eq_true] using hh

/-- Resolve the affine box inequality described by a free coordinate and an upper-endpoint flag. -/
def targetSlabBoxBranch (degree : ℕ) (x : List Bool) : List Bool :=
  let request := pairFst x
  let payload := pairSnd x
  let j := targetSlabUnaryAddress (targetSlabBranchFree x) (payload.drop 1)
  let full := targetSlabShiftAt degree (targetSlabBranchSource x) 0
  let chart := targetSlabChart request
  let code := slabBoxWord (Nat.fromBitsLE (targetSlabSlotWord request)) (3 ^ j) full
    (payload[0]?.getD false) (decide (targetSlabLowerNegative chart j))
  staticSlabCoefficientReply code (targetSlabBitWord request)

/-- The box inequality reads only the source address and the side of the chart. -/
theorem targetSlabBoxBranch_mem_FP (degree : ℕ) : targetSlabBoxBranch degree ∈ FP := by
  have hh := drop_mem_FP pairSnd_mem_FP (UnaryFn.const 1)
  have j := targetSlabUnaryAddress_unary targetSlabBranchFree_unary hh
  have sign := FPPred.getBit pairSnd_mem_FP (UnaryFn.const 0)
  have low := targetSlabLowerNegative_fpPred (mem_FP_comp pairFst_mem_FP targetSlabChart_mem_FP) j
  have full := targetSlabShiftAt_bits_mem_FP degree targetSlabBranchSource_mem_FP
    (constFn_mem_FP [])
  have h := slabBoxBranch_mem_FP j targetSlabBranchSlot_mem_FP full sign low
  have result := staticSlabCoefficientReply_mem_FP h targetSlabBranchBit_mem_FP
  unfold targetSlabBoxBranch
  simpa only [Function.comp_apply, Nat.fromBitsLE_bits, show Nat.fromBitsLE [] = 0 from rfl,
    Bool.decide_eq_true] using result

end Sandwich
