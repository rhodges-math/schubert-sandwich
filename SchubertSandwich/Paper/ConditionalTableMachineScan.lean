import SchubertSandwich.Paper.ConditionalTableMachineInput
import SchubertSandwich.Paper.ConditionalTableScan
import SchubertSandwich.Paper.ConditionalDecoder.TargetMachinePivot
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.NatDivision

/-! # One local step of the deterministic scan of untagged records -/

noncomputable section

namespace Sandwich

open Complexity RelativizedClasses

/-- The context contains the original word, requested digit, and current block start. -/
def tableScanContext (input : List Bool) (requested start : ℕ) : List Bool :=
  pair input (pair requested.bits start.bits)

/-- A scan packet keeps the unconsumed entry stream alongside the context. -/
def tableScanPayload (context stream : List Bool) : List Bool := false :: pair context stream

/-- The scan retains the same record index while consuming the entry suffix. -/
def tableCursorFrame (input : List Bool) (remaining requested start : ℕ)
    (stream : List Bool) : List Bool :=
  phasedRecordFrame false false remaining (tableScanPayload (tableScanContext input requested start)
    stream)

/-- A recursive call starts its scan at the first block. -/
def tableScanFrame (input : List Bool) (remaining requested : ℕ) : List Bool :=
  tableCursorFrame input remaining requested 1 (tableMachineRecords input)

/-- The scan is initialized from the total stream and one compact query address. -/
theorem tableScanFrame_mem_FP {I : List Bool → List Bool} {N R : List Bool → ℕ}
    (input : I ∈ FP) (remaining : DirectoryNat N) (requested : DirectoryNat R) :
    (fun x => tableScanFrame (I x) (N x) (R x)) ∈ FP := by
  have context := mem_FP_pair input (mem_FP_pair requested (constFn_mem_FP [true]))
  have stream := mem_FP_comp (g := tableMachineRecords) input tableMachineRecords_mem_FP
  exact phasedRecordFrame_mem_FP false false remaining
    (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) (mem_FP_pair context stream))

private def scanFields (frame : List Bool) : List Bool := (phasedRecordPayload frame).drop 1
private theorem scanFields_mem_FP : scanFields ∈ FP :=
  drop_mem_FP phasedRecordPayload_mem_FP (.const 1)

private abbrev scanContext (frame : List Bool) : List Bool := pairFst (scanFields frame)
private theorem scanContext_mem_FP : scanContext ∈ FP := mem_FP_comp scanFields_mem_FP
  pairFst_mem_FP

private abbrev scanRaw (frame : List Bool) : List Bool := pairFst (scanContext frame)
private theorem scanRaw_mem_FP : scanRaw ∈ FP := mem_FP_comp scanContext_mem_FP pairFst_mem_FP

private abbrev scanSource (frame : List Bool) : List Bool := endpointMachineSource
  (tableEndpointPrefix (scanRaw frame))

private theorem scanSource_mem_FP : scanSource ∈ FP :=
  mem_FP_comp (g := endpointMachineSource) (mem_FP_comp (g := tableEndpointPrefix)
    scanRaw_mem_FP tableEndpointPrefix_mem_FP) endpointMachineSource_mem_FP

private abbrev scanRequested (frame : List Bool) : List Bool := pairFst (pairSnd (scanContext
  frame))
private theorem scanRequested_mem_FP : scanRequested ∈ FP :=
  mem_FP_comp (mem_FP_comp scanContext_mem_FP pairSnd_mem_FP) pairFst_mem_FP

private abbrev scanStart (frame : List Bool) : List Bool := pairSnd (pairSnd (scanContext frame))
private theorem scanStart_mem_FP : scanStart ∈ FP :=
  mem_FP_comp (mem_FP_comp scanContext_mem_FP pairSnd_mem_FP) pairSnd_mem_FP

/-- A local phase keeps its stored record budget as the controller rank. -/
def tableMachineRecordIndex (frame : List Bool) : List Bool := pairFst (frame.drop 2)

/-- The record rank is read by the fixed phase delimiter. -/
theorem tableMachineRecordIndex_mem_FP : tableMachineRecordIndex ∈ FP :=
  mem_FP_comp (drop_mem_FP id_mem_FP (.const 2)) pairFst_mem_FP

/-- Changing the scan's local tag or any payload leaves its comparison index untouched. -/
theorem tableMachineRecordIndex_spec (low high : Bool) (remaining : ℕ) (data : List Bool) :
    tableMachineRecordIndex (phasedRecordFrame low high remaining data) = remaining.bits := by
  simp only [tableMachineRecordIndex, phasedRecordFrame, List.drop_succ_cons, List.drop_zero,
    pairFst_pair]

/-- Compute the block's end and read the entry whose format is determined by the gap. -/
def tableScanAction (finish : List Bool → List Bool) (frame : List Bool) : List Bool :=
  let source := scanSource frame
  let code := pairSnd (scanFields frame)
  let start := Nat.fromBitsLE (scanStart frame)
  let requested := Nat.fromBitsLE (scanRequested frame)
  let L := Nat.fromBitsLE (targetMachineLengthWord source)
  let d := targetMachineDimension source
  let score := targetMachineScoreRead source (scanStart frame)
  let gap := Nat.fromBitsLE (pairSnd score)
  let next := start + targetAdvanceLength d L start gap
  let read := readTargetTableEntryWord (decide (gap < 4 * d)) code
  if L < start then [false, false, false]
  else if start ≤ requested ∧ requested < next then
    finish (pair (tableMachineRecordIndex frame)
      (pair (scanContext frame) (pair (pairFst score) (pairFst read))))
  else true :: false :: replacePhasePayload frame (tableScanPayload
    (tableScanContext (scanRaw frame) requested next) (pairSnd read))

attribute [local irreducible] targetMachineScoreRead targetMachineDimension targetMachineLengthWord
  readTargetTableEntryWord replacePhasePayload in
/-- The gap, new start, and entry parser use only compact arithmetic. -/
theorem tableScanAction_mem_FP {finish : List Bool → List Bool} (hfinish : finish ∈ FP) :
    tableScanAction finish ∈ FP := by
  let start := DirectoryNat.read scanStart_mem_FP
  let requested := DirectoryNat.read scanRequested_mem_FP
  let L := DirectoryNat.read (mem_FP_comp (g := targetMachineLengthWord) scanSource_mem_FP
    targetMachineLengthWord_mem_FP)
  let d := DirectoryNat.ofUnary (targetMachineDimension_unary.comp scanSource_mem_FP)
  let score := targetMachineScoreRead_mem_FP scanSource_mem_FP scanStart_mem_FP
  let gap := DirectoryNat.read (mem_FP_comp score pairSnd_mem_FP)
  let small := gap.lt ((DirectoryNat.constant 4).mul d)
  let one := DirectoryNat.constant 1
  let large := ((L.sub start).add one).min (gap.div ((DirectoryNat.constant 2).mul d))
  let next := start.add (DirectoryNat.branch small one large)
  let stream := mem_FP_comp scanFields_mem_FP pairSnd_mem_FP
  have read := readTargetTableEntryWord_mem_FP small (pairSnd ∘ scanFields) stream
  have head := mem_FP_comp read pairFst_mem_FP
  have tail := mem_FP_comp read pairSnd_mem_FP
  have found := mem_FP_comp (mem_FP_pair tableMachineRecordIndex_mem_FP
    (mem_FP_pair scanContext_mem_FP (mem_FP_pair (mem_FP_comp score pairFst_mem_FP) head))) hfinish
  have ctx := mem_FP_pair scanRaw_mem_FP (mem_FP_pair requested next)
  have save := replacePhasePayload_mem_FP id_mem_FP
    (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) (mem_FP_pair ctx tail))
  have scan := Cobham.appendFn_mem_FP (constFn_mem_FP [true, false]) save
  exact mem_FP_of_eq (FPPred.ite_mem_FP (L.lt start) (constFn_mem_FP [false, false, false])
    (FPPred.ite_mem_FP ((start.le requested).and (requested.lt next)) found scan)) fun x => by
      unfold tableScanAction
      dsimp only [Function.comp_apply, id_eq]
      by_cases hL : Nat.fromBitsLE (targetMachineLengthWord (scanSource x)) <
          Nat.fromBitsLE (scanStart x)
      · simp only [hL, ite_true]
      · simp only [hL, ite_false, targetAdvanceLength]
        by_cases isBit : Nat.fromBitsLE (pairSnd (targetMachineScoreRead (scanSource x)
            (scanStart x))) < 4 * targetMachineDimension (scanSource x) <;>
          simp only [isBit, ite_true, ite_false, decide_true, decide_false,
            List.singleton_append] <;> rfl

/-- A block of the untagged list is either selected or consumed by one deterministic scan step. -/
theorem tableCursorAction_spec (finish : List Bool → List Bool) (input : List Bool)
    (remaining requested start d L gap pivot : ℕ) (entry : TargetAdvanceRecord)
    (tail : List Bool)
    (size : targetMachineDimension (endpointMachineSource (tableEndpointPrefix input)) = d)
    (length : targetMachineLengthWord (endpointMachineSource (tableEndpointPrefix input)) = L.bits)
    (score : targetMachineScoreRead (endpointMachineSource (tableEndpointPrefix input)) start.bits =
      pair pivot.bits gap.bits)
    (valid : start ≤ L) (format : entry.isBit = decide (gap < 4 * d)) :
    let stream := entry.tableCode ++ tail
    let next := start + targetAdvanceLength d L start gap
    tableScanAction finish (tableCursorFrame input remaining requested start stream) =
      if start ≤ requested ∧ requested < next then
        finish (pair remaining.bits (pair (tableScanContext input requested start)
          (pair pivot.bits entry.code)))
      else (RecordAction.next (tableCursorFrame input remaining requested next tail)).code id := by
  dsimp only
  have read : readTargetTableEntryWord (decide (gap < 4 * d)) (entry.tableCode ++ tail) =
      pair entry.code tail := by
    rw [← format, readTargetTableEntryWord, readTargetTableEntry_code_append]
  simp only [tableScanAction, tableCursorFrame, scanFields, scanSource, scanRaw, scanContext,
    scanRequested, scanStart, phasedRecordPayload_spec,
    tableScanPayload, tableScanContext, List.drop_succ_cons, List.drop_zero, pairFst_pair,
    pairSnd_pair, Nat.fromBitsLE_bits, size, length, score, tableMachineRecordIndex_spec,
    not_lt_of_ge valid, ite_false, read, RecordAction.code, id_eq, replacePhasePayload_spec]

end Sandwich
