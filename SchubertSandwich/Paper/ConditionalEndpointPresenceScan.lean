import SchubertSandwich.Paper.ConditionalEndpointOutputOrder
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.PhasedRecordProgram

/-! # The packed cursor for the unpadded polynomial index -/

namespace Sandwich

open Complexity RelativizedClasses

private def presencePayload (metadata count cursor ordinal : List Bool) (found : Bool) :
    List Bool := true :: false :: found :: pair metadata (pair count (pair cursor ordinal))

private def presenceFields (frame : List Bool) : List Bool := (phasedRecordPayload frame).drop 3

private theorem presenceFields_mem_FP : presenceFields ∈ FP :=
  drop_mem_FP phasedRecordPayload_mem_FP (.const 3)

/-- The main phase stores the cursor and the residual ordinal in binary. -/
def endpointPresenceFrame (record count cursor ordinal : ℕ) (metadata : List Bool)
    (found : Bool) : List Bool :=
  phasedRecordFrame true true record (presencePayload metadata count.bits cursor.bits ordinal.bits
    found)

/-- A presence frame is constructed from its binary fields and the compact payload. -/
theorem endpointPresenceFrame_mem_FP {C J : List Bool → ℕ} {M : List Bool → List Bool}
    (count : DirectoryNat C) (ordinal : DirectoryNat J) (metadata : M ∈ FP) :
    (fun x => endpointPresenceFrame 0 (C x) 0 (J x) (M x) false) ∈ FP := by
  have body := Cobham.appendFn_mem_FP (constFn_mem_FP [true, false, false])
    (mem_FP_pair metadata (mem_FP_pair count (mem_FP_pair (DirectoryNat.constant 0) ordinal)))
  exact phasedRecordFrame_mem_FP true true (DirectoryNat.constant 0) body

/-- Serialized size of a presence frame, with every cursor represented in binary. -/
theorem endpointPresenceFrame_length (count cursor ordinal : ℕ) (metadata : List Bool)
    (found : Bool) :
    (endpointPresenceFrame 0 count cursor ordinal metadata found).length =
      2 * (metadata.length + count.size + cursor.size) + ordinal.size + 13 := by
  simp only [endpointPresenceFrame, phasedRecordFrame, presencePayload, pair_length,
    ← Nat.size_eq_bits_len, show (Nat.bits 0).length = 0 from rfl, List.length_cons]
  omega

/-- The controller begins the degree scan, requests a presence bit, or rejects an exhausted scan. -/
def endpointPresenceAction (presenceFor foundAt : List Bool → List Bool) (frame : List Bool) :
    List Bool :=
  let fields := presenceFields frame
  let metadata := pairFst fields
  let count := pairFst (pairSnd fields)
  let cursor := pairFst (pairSnd (pairSnd fields))
  let payload := pair metadata cursor
  if (phasedRecordPayload frame)[2]?.getD false then true :: false :: foundAt payload
  else if Nat.fromBitsLE cursor < Nat.fromBitsLE count then
    false :: true :: pair (presenceFor payload) frame
  else [false, false, false]

/-- An absent slot advances just the cursor. A present slot also consumes one ordinal. -/
def endpointPresenceResume (request : List Bool) : List Bool :=
  let frame := pairFst request
  let fields := presenceFields frame
  let metadata := pairFst fields
  let count := pairFst (pairSnd fields)
  let cursor := pairFst (pairSnd (pairSnd fields))
  let ordinal := pairSnd (pairSnd (pairSnd fields))
  let present := (pairSnd request)[0]?.getD false
  let found := present && decide (Nat.fromBitsLE ordinal = 0)
  let next := if found then cursor else (Nat.fromBitsLE cursor + 1).bits
  replacePhasePayload frame
    (presencePayload metadata count next (if present then binaryAddressPred ordinal else ordinal)
      found)

/-- The action is computed in polynomial time on the compact cursor and counter. -/
theorem endpointPresenceAction_mem_FP {P F : List Bool → List Bool} (hp : P ∈ FP) (hf : F ∈ FP) :
    endpointPresenceAction P F ∈ FP := by
  have metadata := mem_FP_comp presenceFields_mem_FP pairFst_mem_FP
  have rest := mem_FP_comp presenceFields_mem_FP pairSnd_mem_FP
  have count := mem_FP_comp rest pairFst_mem_FP
  have cursor := mem_FP_comp (mem_FP_comp rest pairSnd_mem_FP) pairFst_mem_FP
  have data := mem_FP_pair metadata cursor
  have found := Cobham.appendFn_mem_FP (constFn_mem_FP [true, false]) (mem_FP_comp data hf)
  have ask := Cobham.appendFn_mem_FP (constFn_mem_FP [false, true])
    (mem_FP_pair (mem_FP_comp data hp) id_mem_FP)
  exact FPPred.ite_mem_FP (FPPred.getBit phasedRecordPayload_mem_FP (.const 2)) found
    (FPPred.ite_mem_FP (binaryAddressLt_fpPred cursor count) ask (constFn_mem_FP [false, false,
      false]))

/-- The response handler copies the saved fields and updates the two short counters. -/
theorem endpointPresenceResume_mem_FP : endpointPresenceResume ∈ FP := by
  have fields := mem_FP_comp pairFst_mem_FP presenceFields_mem_FP
  have metadata := mem_FP_comp fields pairFst_mem_FP
  have rest := mem_FP_comp fields pairSnd_mem_FP
  have count := mem_FP_comp rest pairFst_mem_FP
  have tail := mem_FP_comp rest pairSnd_mem_FP
  have cursor := mem_FP_comp tail pairFst_mem_FP
  have ordinal := mem_FP_comp tail pairSnd_mem_FP
  let present := FPPred.getBit pairSnd_mem_FP (.const 0)
  let zero := (DirectoryNat.read ordinal).eq (.constant 0)
  let found := present.and zero
  have next := FPPred.ite_mem_FP found cursor (binaryAddressAdd_mem_FP cursor (constFn_mem_FP
    [true]))
  have remain := FPPred.ite_mem_FP present (mem_FP_comp ordinal binaryAddressPred_mem_FP) ordinal
  refine mem_FP_of_eq (replacePhasePayload_mem_FP pairFst_mem_FP
    (Cobham.appendFn_mem_FP (constFn_mem_FP [true, false]) (Cobham.appendFn_mem_FP
      (FPPred.flag_mem_FP found) (mem_FP_pair metadata (mem_FP_pair count (mem_FP_pair next
        remain))))))
    fun x => ?_
  unfold endpointPresenceResume presencePayload
  by_cases h : (pairSnd x)[0]?.getD false <;>
    simp [h, show Nat.fromBitsLE [true] = 1 from rfl]

/-- The only query address is the current padded output position. -/
theorem endpointPresenceAction_spec (presenceFor foundAt : List Bool → List Bool)
    (record count cursor ordinal : ℕ) (metadata : List Bool) (found : Bool) :
    let frame := endpointPresenceFrame record count cursor ordinal metadata found
    endpointPresenceAction presenceFor foundAt frame =
      if found then true :: false :: foundAt (pair metadata cursor.bits)
      else if cursor < count then false :: true :: pair (presenceFor (pair metadata cursor.bits))
        frame
      else [false, false, false] := by
  simp only [endpointPresenceAction, presenceFields, endpointPresenceFrame,
    phasedRecordPayload_spec, presencePayload, List.drop_succ_cons, List.drop_zero, pairFst_pair,
    pairSnd_pair, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    Nat.fromBitsLE_bits]

/-- The first two local tags identify the presence-scan branch of the main controller. -/
theorem endpointPresenceFrame_tags (record count cursor ordinal : ℕ) (metadata : List Bool)
    (found : Bool) :
    let code := phasedRecordPayload (endpointPresenceFrame record count cursor ordinal metadata
      found)
    code[0]?.getD false = true ∧ code[1]?.getD false = false := by
  simp [endpointPresenceFrame, phasedRecordPayload_spec, presencePayload]

/-- A reply preserves the rank and data and changes exactly the selected scan fields. -/
theorem endpointPresenceResume_spec (record count cursor ordinal : ℕ) (metadata : List Bool)
    (found bit : Bool) :
    let frame := endpointPresenceFrame record count cursor ordinal metadata found
    let done := bit && decide (ordinal = 0)
    endpointPresenceResume (pair frame [bit]) = endpointPresenceFrame record count
      (if done then cursor else cursor + 1) (if bit then ordinal - 1 else ordinal) metadata done
        := by
  cases bit <;> by_cases h : ordinal = 0 <;>
    simp [endpointPresenceResume, endpointPresenceFrame, presenceFields, presencePayload,
      phasedRecordPayload_spec, replacePhasePayload_spec, Nat.fromBitsLE_bits, h,
      binaryAddressPred_bits, show Nat.fromBitsLE [] = 0 from rfl,
      show binaryAddressPred [] = [] from rfl]

end Sandwich
