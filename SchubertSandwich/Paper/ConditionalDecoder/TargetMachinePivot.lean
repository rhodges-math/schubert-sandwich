import SchubertSandwich.Paper.ConditionalDecoder.TargetMachineLookup

/-! # Recompute the correctly tie-broken pivot and gap at a record start -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- Check the two minimum score keys for the decoded bins at the current start. -/
def targetMachineScoreRead (x start : List Bool) : List Bool :=
  let count := (pairFst (targetMachineRecords x)).length
  let d := targetMachineDimension x
  let width := targetRecordWalkWidth d (Nat.fromBitsLE (targetMachineLengthWord x)) count
  let values := targetScoreScanWords width d start (targetMachineBinAt x)
  pair values.1 values.2

/-- Choosing the slab pivot and reading the gap are polynomial-time in the compact fields. -/
theorem targetMachineScoreRead_mem_FP {X S : List Bool → List Bool}
    (hx : X ∈ FP) (hs : S ∈ FP) :
    (fun x => targetMachineScoreRead (X x) (S x)) ∈ FP := by
  have n := targetMachineDimension_unary.comp hx
  have L := mem_FP_comp hx targetMachineLengthWord_mem_FP
  have records := mem_FP_comp hx targetMachineRecords_mem_FP
  have count := UnaryFn.length (mem_FP_comp records pairFst_mem_FP)
  have width := targetRecordWalkWidth_unary n count L
  have bins := targetMachineBinAt_mem_FP (mem_FP_comp pairFst_mem_FP hx) (UnaryFn.length
    pairSnd_mem_FP)
  exact targetScoreScanWords_mem_FP (Bins := fun x => targetMachineBinAt (X x)) width n hs bins

end Sandwich
