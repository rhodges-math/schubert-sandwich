import SchubertSandwich.Paper.ConditionalTableMachineScan
import SchubertSandwich.Paper.ConditionalEndpointMachineShape
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.PackedOracleWorker

/-! # Endpoint calls and continuations for the table-bit program -/

noncomputable section

namespace Sandwich

open Complexity RelativizedClasses CircuitIteration

/-- The subroutine saves the shared input, the endpoint prefix, and the first-bit continuation. -/
def tableWorkerContext (input header : List Bool) (remaining scale : ℕ)
    (second first : Bool) : List Bool :=
  pair (pair remaining.bits input) (pair header (pair scale.bits [second, first]))

/-- The suffix requests place `scale` first and place `scale + 1` after that reply. -/
def tableEndpointRequest (header : List Bool) (scale : ℕ) (second : Bool) : List Bool :=
  header ++ (true :: false :: (scale + second.toNat).bits)

/-- The subroutine starts the same bounded endpoint record program at the chosen bit request. -/
def tableWorkerFrame (input header : List Bool) (remaining scale : ℕ)
    (second first : Bool) : List Bool :=
  phasedRecordFrame true false remaining (packedOracleWorkerPayload
    (tableWorkerContext input header remaining scale second first)
    (pair [] (tableEndpointRequest header scale second)))

/-- Both endpoint calls construct compact inputs, including the possibly very large place value. -/
theorem tableWorkerFrame_mem_FP {I P : List Bool → List Bool} {R S : List Bool → ℕ}
    (hi : I ∈ FP) (hp : P ∈ FP) (hr : DirectoryNat R) (hs : DirectoryNat S)
    {Mode First : List Bool → Prop} (hm : FPPred Mode) (hf : FPPred First) :
    (fun x => tableWorkerFrame (I x) (P x) (R x) (S x) (by classical exact decide (Mode x))
      (by classical exact decide (First x))) ∈ FP := by
  classical
  have left := mem_FP_pair hr hi
  have flags := Cobham.appendFn_mem_FP (FPPred.flag_mem_FP hm) (FPPred.flag_mem_FP hf)
  have right := mem_FP_pair hp (mem_FP_pair hs flags)
  let inc := DirectoryNat.branch hm (.constant 1) (.constant 0)
  have suffix := Cobham.appendFn_mem_FP (constFn_mem_FP [true, false]) (hs.add inc)
  have req := Cobham.appendFn_mem_FP hp suffix
  refine mem_FP_of_eq (phasedRecordFrame_mem_FP true false hr
    (mem_FP_pair (mem_FP_pair left right) (mem_FP_pair (constFn_mem_FP []) req))) (fun x => ?_)
  by_cases h : Mode x <;>
    simp [tableWorkerFrame, tableWorkerContext, packedOracleWorkerPayload, tableEndpointRequest, h]

/-- Replace the endpoint's free digit suffix by the requested nonnegative position. -/
theorem tableEndpointRequest_eq (header : List Bool) (scale : ℕ) (second : Bool) :
    tableEndpointRequest header scale second =
      header ++ (DyadicBitRequest.digit ((scale + second.toNat : ℕ) : ℤ)).code := by
  simp only [tableEndpointRequest, DyadicBitRequest.code, Int.natAbs_natCast,
    not_lt_of_ge (Int.natCast_nonneg _), decide_false]

private abbrev workerOwner (word : List Bool) : List Bool := pairFst (pairFst word)
private abbrev workerTableWord (word : List Bool) : List Bool := pairSnd (pairFst (pairFst word))
private abbrev workerRemaining (word : List Bool) : List Bool := pairFst (workerOwner word)
private abbrev workerTail (word : List Bool) : List Bool := pairSnd (pairFst word)
private abbrev workerPrefix (word : List Bool) : List Bool := pairFst (workerTail word)
private abbrev workerScale (word : List Bool) : List Bool := pairFst (pairSnd (workerTail word))
private abbrev workerFlags (word : List Bool) : List Bool := pairSnd (pairSnd (workerTail word))

private abbrev workerAddress (word : List Bool) : ℕ := Nat.fromBitsLE (pairSnd word).reverse

/-- Only positive positions strictly before the current block need a recursive lookup. -/
def tableWorkerUsable (word : List Bool) : Bool :=
  decide (1 ≤ workerAddress word ∧ workerAddress word < endpointMachineIndex 0 (workerPrefix word))

/-- Deciding whether to recurse uses two comparisons of binary indices. -/
theorem tableWorkerUsable_pred : FPPred (fun x => tableWorkerUsable x = true) := by
  let header := mem_FP_comp (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairFst_mem_FP
  let start := (endpointMachineIndex_directory 0).comp header
  let key := DirectoryNat.read (mem_FP_comp pairSnd_mem_FP reverse_mem_FP)
  apply (((DirectoryNat.constant 1).le key).and (key.lt start)).of_iff
  intro x
  simp only [tableWorkerUsable, decide_eq_true_eq, Function.comp_apply]

/-- A membership query scans for its positive one-based address at a strictly smaller rank. -/
def tableWorkerEarlier (word : List Bool) : List Bool :=
  tableScanFrame (workerTableWord word) (Nat.fromBitsLE (workerRemaining word) - 1) (workerAddress
    word)

/-- Opening a recursive record needs no copy of a simulated endpoint stack. -/
theorem tableWorkerEarlier_mem_FP : tableWorkerEarlier ∈ FP := by
  let owner := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have input := mem_FP_comp owner pairSnd_mem_FP
  let remaining := DirectoryNat.read (mem_FP_comp owner pairFst_mem_FP)
  let key := DirectoryNat.read (mem_FP_comp pairSnd_mem_FP reverse_mem_FP)
  exact tableScanFrame_mem_FP input (remaining.sub (.constant 1)) key

/-- After the first complete request, start the second. After the second, return the xor. -/
def tableWorkerFinish (word : List Bool) : List Bool :=
  let reply := (pairSnd word)[0]?.getD false
  let flags := workerFlags word
  if flags[0]?.getD false then [false, false, flags[1]?.getD false ^^ reply]
  else true :: false :: tableWorkerFrame (workerTableWord word) (workerPrefix word)
    (Nat.fromBitsLE (workerRemaining word)) (Nat.fromBitsLE (workerScale word)) true reply

/-- Resuming a block after a complete request either makes a second request or returns one bit. -/
theorem tableWorkerFinish_mem_FP : tableWorkerFinish ∈ FP := by
  let owner := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  let tail := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  let tailRest := mem_FP_comp tail pairSnd_mem_FP
  let input := mem_FP_comp owner pairSnd_mem_FP
  let remaining := DirectoryNat.read (mem_FP_comp owner pairFst_mem_FP)
  let header := mem_FP_comp tail pairFst_mem_FP
  let scale := DirectoryNat.read (mem_FP_comp tailRest pairFst_mem_FP)
  let flags := mem_FP_comp tailRest pairSnd_mem_FP
  let already := FPPred.getBit flags (.const 0)
  let first := FPPred.getBit flags (.const 1)
  let reply := FPPred.getBit pairSnd_mem_FP (.const 0)
  have combine := FPPred.ite_mem_FP first (FPPred.flag_mem_FP reply.not)
    (FPPred.flag_mem_FP reply)
  have done := Cobham.appendFn_mem_FP (constFn_mem_FP [false, false]) combine
  have next := Cobham.appendFn_mem_FP (constFn_mem_FP [true, false])
    (tableWorkerFrame_mem_FP input header remaining scale (FPPred.const True) reply)
  refine mem_FP_of_eq (FPPred.ite_mem_FP already done next) fun x => ?_
  cases hs : (workerFlags x)[0]?.getD false <;>
    cases hf : (workerFlags x)[1]?.getD false <;>
    cases hr : (pairSnd x)[0]?.getD false <;> simp [tableWorkerFinish, hs, hf, hr]

/-- The active call's saved prefix supplies the boundary used to test membership addresses. -/
theorem tableWorkerUsable_spec (input header address : List Bool) (remaining scale : ℕ)
    (second first : Bool) :
    tableWorkerUsable (pair (tableWorkerContext input header remaining scale second first)
      address) =
      decide (1 ≤ Nat.fromBitsLE address.reverse ∧
        Nat.fromBitsLE address.reverse < endpointMachineIndex 0 header) := by
  simp only [tableWorkerUsable, tableWorkerContext, workerAddress, workerPrefix, workerTail,
    pairFst_pair, pairSnd_pair]

/-- Recursion restarts the description scan for the address from the membership tape. -/
theorem tableWorkerEarlier_spec (input header address : List Bool) (remaining scale : ℕ)
    (second first : Bool) :
    tableWorkerEarlier (pair (tableWorkerContext input header remaining scale second first)
      address) =
      tableScanFrame input (remaining - 1) (Nat.fromBitsLE address.reverse) := by
  simp only [tableWorkerEarlier, tableWorkerContext, workerTableWord, workerRemaining, workerOwner,
    workerAddress, pairFst_pair, pairSnd_pair, Nat.fromBitsLE_bits]

/-- The first completion launches the next digit and the second completion combines the bits. -/
theorem tableWorkerFinish_spec (input header : List Bool) (remaining scale : ℕ)
    (second first reply : Bool) :
    tableWorkerFinish (pair (tableWorkerContext input header remaining scale second first)
      [reply]) =
      if second then (RecordAction.answer (first ^^ reply)).code id
      else (RecordAction.next (tableWorkerFrame input header remaining scale true reply)).code id
        := by
  simp only [tableWorkerFinish, tableWorkerContext, workerFlags, workerTableWord, workerPrefix,
    workerScale, workerTail, workerRemaining, workerOwner, pairFst_pair, pairSnd_pair,
    Nat.fromBitsLE_bits, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    RecordAction.code, id_eq]

end Sandwich
