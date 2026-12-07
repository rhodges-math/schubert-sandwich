import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.PhasedRecordProgram
import SchubertSandwich.Paper.ConditionalDecoder.EndpointDegreeScan
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordStack

/-! # A packed descending degree scan in the table record phase -/

namespace Sandwich

open Complexity RelativizedClasses

private def degreeScanPayload (metadata degree width cursor : List Bool) (found : Bool) :
    List Bool :=
  false :: found :: pair metadata (pair degree (pair width cursor))

private def degreeScanFields (frame : List Bool) : List Bool :=
  (phasedRecordPayload frame).drop 2

private theorem degreeScanFields_mem_FP : degreeScanFields ∈ FP :=
  drop_mem_FP phasedRecordPayload_mem_FP (UnaryFn.const 2)

/-- The outer table-record phase keeps a short degree counter and magnitude cursor. -/
def degreeScanFrame (record degree width cursor : ℕ) (metadata : List Bool) (found : Bool) :
    List Bool :=
  phasedRecordFrame true true record (degreeScanPayload metadata degree.bits width.bits
    cursor.bits found)

/-- The record's endpoint phase tag comes before at least two local flags. -/
theorem degreeScanFrame_payload (record degree width cursor : ℕ) (metadata : List Bool)
    (found : Bool) :
    let payload := phasedRecordPayload (degreeScanFrame record degree width cursor metadata found)
    payload.length ≠ 1 ∧ payload[0]?.getD false = false := by
  simp [degreeScanFrame, degreeScanPayload, phasedRecordPayload_spec]

/-- Serialized size of the descending degree search's local record. -/
theorem degreeScanFrame_length (degree width cursor : ℕ) (metadata : List Bool) (found : Bool) :
    (degreeScanFrame 0 degree width cursor metadata found).length =
      2 * (metadata.length + degree.size + width.size) + cursor.size + 12 := by
  simp only [degreeScanFrame, phasedRecordFrame, degreeScanPayload, pair_length,
    Nat.size_eq_bits_len, Nat.size_zero, List.length_cons]
  omega

/-- Continue at a found degree, read one magnitude bit or decrease the remaining degree. -/
def degreeScanAction (coefficientFor foundDegree : List Bool → List Bool) (frame : List Bool) :
    List Bool :=
  let fields := degreeScanFields frame
  let metadata := pairFst fields
  let degree := pairFst (pairSnd fields)
  let width := pairFst (pairSnd (pairSnd fields))
  let cursor := pairSnd (pairSnd (pairSnd fields))
  if (phasedRecordPayload frame)[1]?.getD false then
    true :: false :: foundDegree (pair metadata degree)
  else if Nat.fromBitsLE cursor < Nat.fromBitsLE width then
    false :: true :: pair (coefficientFor (pair metadata (pair degree cursor))) frame
  else if Nat.fromBitsLE degree = 0 then [false, false, false]
  else
    true :: false :: replacePhasePayload frame
      (degreeScanPayload metadata (binaryAddressPred degree) width [] false)

/-- Advance the cursor on false, or mark a successful degree with a zero cursor on true. -/
def degreeScanResume (request : List Bool) : List Bool :=
  let frame := pairFst request
  let fields := degreeScanFields frame
  let metadata := pairFst fields
  let degree := pairFst (pairSnd fields)
  let width := pairFst (pairSnd (pairSnd fields))
  let cursor := pairSnd (pairSnd (pairSnd fields))
  let bit := (pairSnd request)[0]?.getD false
  let next := if bit then [] else (Nat.fromBitsLE cursor + 1).bits
  replacePhasePayload frame (degreeScanPayload metadata degree width next bit)

/-- The degree loop has a polynomial-time step even when its numerical range is exponential. -/
theorem degreeScanAction_mem_FP {Coeff Found : List Bool → List Bool}
    (hc : Coeff ∈ FP) (hf : Found ∈ FP) : degreeScanAction Coeff Found ∈ FP := by
  have metadata := mem_FP_comp degreeScanFields_mem_FP pairFst_mem_FP
  have rest := mem_FP_comp degreeScanFields_mem_FP pairSnd_mem_FP
  have degree := mem_FP_comp rest pairFst_mem_FP
  have coords := mem_FP_comp rest pairSnd_mem_FP
  have width := mem_FP_comp coords pairFst_mem_FP
  have cursor := mem_FP_comp coords pairSnd_mem_FP
  have enter := Cobham.appendFn_mem_FP (constFn_mem_FP [true, false])
    (mem_FP_comp (mem_FP_pair metadata degree) hf)
  have ask := Cobham.appendFn_mem_FP (constFn_mem_FP [false, true])
    (mem_FP_pair (mem_FP_comp (mem_FP_pair metadata (mem_FP_pair degree cursor)) hc) id_mem_FP)
  have prev := mem_FP_comp degree binaryAddressPred_mem_FP
  have update := replacePhasePayload_mem_FP id_mem_FP
    (Cobham.appendFn_mem_FP (constFn_mem_FP [false, false])
      (mem_FP_pair metadata (mem_FP_pair prev (mem_FP_pair width (constFn_mem_FP [])))))
  have above := binaryAddressLt_fpPred (constFn_mem_FP []) degree
  have hzero : FPPred (fun frame => Nat.fromBitsLE (pairFst (pairSnd (degreeScanFields frame)))
    = 0) :=
    above.not.of_iff (fun frame => by
      change (¬0 < Nat.fromBitsLE (pairFst (pairSnd (degreeScanFields frame)))) ↔ _
      exact ⟨Nat.eq_zero_of_not_pos, fun h => h.symm ▸ Nat.lt_irrefl 0⟩)
  exact FPPred.ite_mem_FP (FPPred.getBit phasedRecordPayload_mem_FP (UnaryFn.const 1)) enter
    (FPPred.ite_mem_FP (binaryAddressLt_fpPred cursor width) ask
      (FPPred.ite_mem_FP hzero (constFn_mem_FP [false, false, false])
        (Cobham.appendFn_mem_FP (constFn_mem_FP [true, false]) update)))

/-- Updating a returned bit copies a constant number of fields. -/
theorem degreeScanResume_mem_FP : degreeScanResume ∈ FP := by
  have fields := mem_FP_comp (f := pairFst) (g := degreeScanFields)
    pairFst_mem_FP degreeScanFields_mem_FP
  have metadata := mem_FP_comp fields pairFst_mem_FP
  have rest := mem_FP_comp fields pairSnd_mem_FP
  have degree := mem_FP_comp rest pairFst_mem_FP
  have coords := mem_FP_comp rest pairSnd_mem_FP
  have width := mem_FP_comp coords pairFst_mem_FP
  have cursor := mem_FP_comp coords pairSnd_mem_FP
  have bit := getBit_mem_FP pairSnd_mem_FP (UnaryFn.const 0)
  have hnext := FPPred.ite_mem_FP (FPPred.getBit pairSnd_mem_FP (UnaryFn.const 0))
    (constFn_mem_FP []) (binaryAddressAdd_mem_FP cursor (constFn_mem_FP [true]))
  exact replacePhasePayload_mem_FP pairFst_mem_FP
    (Cobham.appendFn_mem_FP (constFn_mem_FP [false])
      (Cobham.appendFn_mem_FP bit (mem_FP_pair metadata (mem_FP_pair degree (mem_FP_pair
        width hnext)))))

/-- Every coefficient read or cursor change preserves the addressed record. -/
theorem degreeScanAction_spec (coefficientFor foundDegree : List Bool → List Bool)
    (record degree width cursor : ℕ) (metadata : List Bool) (found : Bool) :
    let frame := degreeScanFrame record degree width cursor metadata found
    degreeScanAction coefficientFor foundDegree frame =
      if found then true :: false :: foundDegree (pair metadata degree.bits)
      else if cursor < width then false :: true ::
        pair (coefficientFor (pair metadata (pair degree.bits cursor.bits))) frame
      else if degree = 0 then [false, false, false]
      else true :: false :: degreeScanFrame record (degree - 1) width 0 metadata false := by
  simp only [degreeScanAction, degreeScanFields, degreeScanFrame, phasedRecordPayload_spec,
    degreeScanPayload, List.drop_succ_cons, List.drop_zero, pairFst_pair, pairSnd_pair,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.fromBitsLE_bits,
      binaryAddressPred_bits,
    replacePhasePayload_spec]
  rfl

/-- A false bit advances the same coefficient scan. A true bit chooses this degree. -/
theorem degreeScanResume_spec (record degree width cursor : ℕ) (metadata : List Bool)
    (found bit : Bool) :
    degreeScanResume (pair (degreeScanFrame record degree width cursor metadata found) [bit]) =
      degreeScanFrame record degree width (if bit then 0 else cursor + 1) metadata bit := by
  cases bit <;>
    simp [degreeScanResume, degreeScanFrame, degreeScanFields, phasedRecordPayload_spec,
      degreeScanPayload, Nat.fromBitsLE_bits, replacePhasePayload_spec]

end Sandwich

