import SchubertSandwich.Paper.ConditionalEndpointRootCall
import SchubertSandwich.Paper.ConditionalEndpointDigitAddress
import SchubertSandwich.Paper.ConditionalEndpointPresenceScan

/-! # The final root request for a digit or the sign -/

noncomputable section

namespace Sandwich

open Complexity RelativizedClasses

private def resultPayload (context degree limit cursor : List Bool)
    (done scanning magnitude value : Bool) : List Bool :=
  [true, true, done, scanning, magnitude, value] ++ pair context (pair degree (pair limit cursor))

/-- Phase three keeps the same rank during the degree, magnitude and sign scans. -/
def endpointResultFrame (context : List Bool) (degree limit cursor : ℕ)
    (done scanning magnitude value : Bool) : List Bool :=
  phasedRecordFrame true true 0 (resultPayload context degree.bits limit.bits cursor.bits
    done scanning magnitude value)

/-- The final scan stores only the binary degree, cursor and limit besides its saved context. -/
theorem endpointResultFrame_length (context : List Bool) (degree limit cursor : ℕ)
    (done scanning magnitude value : Bool) :
    (endpointResultFrame context degree limit cursor done scanning magnitude value).length =
      2 * (context.length + degree.size + limit.size) + cursor.size + 16 := by
  simp only [endpointResultFrame, phasedRecordFrame, resultPayload, pair_length,
    Nat.size_eq_bits_len, Nat.size_zero, List.length_append, List.length_cons, List.length_nil]
  omega

private def resultFields (frame : List Bool) : List Bool := (phasedRecordPayload frame).drop 6

private theorem resultFields_mem_FP : resultFields ∈ FP :=
  drop_mem_FP phasedRecordPayload_mem_FP (.const 6)

/-- A bounded magnitude request or a sign request opens the indexed root machine. -/
def endpointResultAction (rootCall : List Bool → List Bool) (frame : List Bool) : List Bool :=
  let flags := phasedRecordPayload frame
  let data := resultFields frame
  let context := pairFst data
  let degree := pairFst (pairSnd data)
  let limits := pairSnd (pairSnd data)
  let limit := Nat.fromBitsLE (pairFst limits)
  let cursor := pairSnd limits
  let magnitude := flags[4]?.getD false
  if flags[2]?.getD false then [false, false, flags[5]?.getD false]
  else if magnitude && decide (limit ≤ Nat.fromBitsLE cursor) then [false, false, false]
  else false :: true :: pair (rootCall (pair context (pair degree (magnitude :: cursor)))) frame

/-- The result controller makes either one indexed call or one polynomial-time comparison. -/
theorem endpointResultAction_mem_FP {root : List Bool → List Bool} (hroot : root ∈ FP) :
    endpointResultAction root ∈ FP := by
  let flags (i : ℕ) := FPPred.getBit phasedRecordPayload_mem_FP (UnaryFn.const i)
  have context := mem_FP_comp resultFields_mem_FP pairFst_mem_FP
  have rest := mem_FP_comp resultFields_mem_FP pairSnd_mem_FP
  have degree := mem_FP_comp rest pairFst_mem_FP
  have limits := mem_FP_comp rest pairSnd_mem_FP
  have cursor := mem_FP_comp limits pairSnd_mem_FP
  let limit := DirectoryNat.read (mem_FP_comp limits pairFst_mem_FP)
  let tooHigh := (flags 4).and (limit.le (DirectoryNat.read cursor))
  let bit := Cobham.appendFn_mem_FP (FPPred.flag_mem_FP (flags 4)) cursor
  let child := mem_FP_comp (mem_FP_pair context (mem_FP_pair degree bit)) hroot
  let call := Cobham.appendFn_mem_FP (constFn_mem_FP [false, true]) (mem_FP_pair child id_mem_FP)
  let done := Cobham.appendFn_mem_FP (constFn_mem_FP [false, false]) (FPPred.flag_mem_FP (flags 5))
  refine mem_FP_of_eq (FPPred.ite_mem_FP (flags 2) done
    (FPPred.ite_mem_FP tooHigh (constFn_mem_FP [false, false, false]) call)) fun x => ?_
  by_cases h : (phasedRecordPayload x)[4]?.getD false = true <;>
    simp [endpointResultAction, h]

/-- After a scan step that sees a zero, move to the next position. Otherwise the returned bit is
the result. -/
def endpointResultResume (request : List Bool) : List Bool :=
  let frame := pairFst request
  let data := resultFields frame
  let context := pairFst data
  let degree := pairFst (pairSnd data)
  let limits := pairSnd (pairSnd data)
  let limit := pairFst limits
  let cursor := Nat.fromBitsLE (pairSnd limits)
  let scanning := (phasedRecordPayload frame)[3]?.getD false
  let value := (pairSnd request)[0]?.getD false
  let keepScan := scanning && !value
  replacePhasePayload frame (resultPayload context degree limit
    (if keepScan then (cursor + 1).bits else []) (!scanning) keepScan keepScan value)

/-- A resumption needs the old record and one Boolean answer. -/
theorem endpointResultResume_mem_FP : endpointResultResume ∈ FP := by
  have data := mem_FP_comp (f := pairFst) (g := resultFields) pairFst_mem_FP resultFields_mem_FP
  have context := mem_FP_comp data pairFst_mem_FP
  have rest := mem_FP_comp data pairSnd_mem_FP
  have degree := mem_FP_comp rest pairFst_mem_FP
  have limits := mem_FP_comp rest pairSnd_mem_FP
  have limit := mem_FP_comp limits pairFst_mem_FP
  have cursor := mem_FP_comp limits pairSnd_mem_FP
  let scan := FPPred.getBit (mem_FP_comp pairFst_mem_FP phasedRecordPayload_mem_FP) (.const 3)
  let value := FPPred.getBit pairSnd_mem_FP (.const 0)
  let next := scan.and value.not
  have flag := FPPred.flag_mem_FP next
  have number := (DirectoryNat.read cursor).add (.constant 1)
  have step := FPPred.ite_mem_FP next number (constFn_mem_FP [])
  have out := mem_FP_pair context (mem_FP_pair degree (mem_FP_pair limit step))
  have flags := Cobham.appendFn_mem_FP (constFn_mem_FP [true, true])
    (Cobham.appendFn_mem_FP (FPPred.flag_mem_FP scan.not) (Cobham.appendFn_mem_FP flag
      (Cobham.appendFn_mem_FP flag (FPPred.flag_mem_FP value))))
  refine mem_FP_of_eq (replacePhasePayload_mem_FP pairFst_mem_FP (Cobham.appendFn_mem_FP flags out))
    fun x => ?_
  by_cases scan : (phasedRecordPayload (pairFst x))[3]?.getD false = true <;>
    by_cases value : (pairSnd x)[0]?.getD false = true <;>
    simp [endpointResultResume, resultPayload, scan, value]

/-- Select the digit request or the sign request after the degree is known. The binary point of
the approximant is `precision + 2` places from its units digit. -/
def endpointFoundDegree (x : List Bool) : List Bool :=
  let metadata := pairFst x
  let coefficient := pairFst metadata
  let root := pairFst (pairSnd metadata)
  let request := pairSnd (pairSnd metadata)
  let width := (Nat.fromBitsLE (pairFst (pairSnd (pairSnd coefficient))) + 1) *
    Nat.fromBitsLE (pairFst (pairSnd coefficient))
  let precision := Nat.fromBitsLE (pairFst root)
  let limit := width + precision + 5
  let degree := Nat.fromBitsLE (pairSnd x)
  let context := pair coefficient root
  if request[0]?.getD false then
    let offset := endpointDigitOffsetCode (precision + 2) request
    endpointResultFrame context degree limit (min limit (Nat.fromBitsLE (offset.drop 1)))
      (!offset[0]?.getD false) false true false
  else endpointResultFrame context degree limit 0 false false false false

/-- The result frame stores only the compact digit arithmetic and the short scan fields. -/
theorem endpointFoundDegree_mem_FP : endpointFoundDegree ∈ FP := by
  have coeff := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have rest := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have root := mem_FP_comp rest pairFst_mem_FP
  have request := mem_FP_comp rest pairSnd_mem_FP
  have context := mem_FP_pair coeff root
  have parms := mem_FP_comp coeff pairSnd_mem_FP
  let factor := DirectoryNat.read (mem_FP_comp parms pairFst_mem_FP)
  let w := DirectoryNat.read (mem_FP_comp (mem_FP_comp parms pairSnd_mem_FP) pairFst_mem_FP)
  let precision := DirectoryNat.read (mem_FP_comp root pairFst_mem_FP)
  let limit := (((w.add (.constant 1)).mul factor).add precision).add (.constant 5)
  let degree := DirectoryNat.read pairSnd_mem_FP
  have offset := endpointDigitOffsetCode_mem_FP (precision.add (.constant 2)) request
  have skip := FPPred.flag_mem_FP (FPPred.getBit offset (.const 0)).not
  have idx := limit.min (DirectoryNat.read (drop_mem_FP offset (.const 1)))
  have base {C : List Bool → List Bool} (tags : C ∈ FP) {I : List Bool → ℕ} (hi : DirectoryNat I) :=
    phasedRecordFrame_mem_FP true true (R := fun _ => 0) (constFn_mem_FP [])
      (Cobham.appendFn_mem_FP tags (mem_FP_pair context
        (mem_FP_pair degree (mem_FP_pair limit hi))))
  have digit := base (Cobham.appendFn_mem_FP (constFn_mem_FP [true, true])
    (Cobham.appendFn_mem_FP skip (constFn_mem_FP [false, true, false]))) idx
  have sign := base (constFn_mem_FP [true, true, false, false, false, false])
    (DirectoryNat.constant 0)
  refine mem_FP_of_eq (FPPred.ite_mem_FP (FPPred.getBit request (.const 0)) digit sign) fun x => ?_
  simp only [endpointFoundDegree, endpointResultFrame, resultPayload,
    List.cons_append, List.nil_append, Function.comp_apply, decide_not, Bool.decide_eq_true]

/-- The result frame encodes the sign request or the requested offset, clipped at the zero
boundary. -/
theorem endpointFoundDegree_spec (context : List Bool) (factor width slot precision root degree : ℕ)
    (request : DyadicBitRequest) :
    let coeff := pair context (pair factor.bits (pair width.bits slot.bits))
    let rootFields := pair precision.bits root.bits
    let metadata := pair coeff (pair rootFields request.code)
    let base := pair coeff rootFields
    let limit := (width + 1) * factor + precision + 5
    endpointFoundDegree (pair metadata degree.bits) =
      match request with
      | .sign => endpointResultFrame base degree limit 0 false false false false
      | .digit pos =>
        match endpointDigitOffset (precision + 2) (DyadicBitRequest.digit pos).code with
        | none => endpointResultFrame base degree limit 0 true false true false
        | some address => endpointResultFrame base degree limit (min limit address) false false
          true false := by
  cases request with
  | sign => simp only [endpointFoundDegree, pairFst_pair, pairSnd_pair, Nat.fromBitsLE_bits,
      DyadicBitRequest.code, List.getElem?_cons_zero, Option.getD_some, Bool.false_eq_true,
        ite_false]
  | digit pos =>
    simp only [endpointFoundDegree, pairFst_pair, pairSnd_pair, Nat.fromBitsLE_bits]
    have tag : (DyadicBitRequest.digit pos).code[0]?.getD false = true := rfl
    rw [ite_eq_left tag]
    cases h : endpointDigitOffset (precision + 2) (DyadicBitRequest.digit pos).code <;>
      simp [endpointDigitOffsetCode, h, Nat.fromBitsLE_bits, show Nat.fromBitsLE [] = 0 from rfl]

/-- The main dispatcher identifies the result scan by its two true tags. -/
theorem endpointResultFrame_tags (context : List Bool) (degree limit cursor : ℕ)
    (done scanning magnitude value : Bool) :
    let flags := phasedRecordPayload (endpointResultFrame context degree limit cursor done scanning
      magnitude value)
    flags[0]?.getD false = true ∧ flags[1]?.getD false = true := by
  simp [endpointResultFrame, resultPayload, phasedRecordPayload_spec]

/-- The result phase asks exactly the indexed root word while its requested bit is in range. -/
theorem endpointResultAction_spec (rootCall : List Bool → List Bool) (context : List Bool)
    (degree limit cursor : ℕ) (done scanning magnitude value : Bool) :
    let frame := endpointResultFrame context degree limit cursor done scanning magnitude value
    endpointResultAction rootCall frame =
      if done then [false, false, value]
      else if magnitude ∧ limit ≤ cursor then [false, false, false]
      else false :: true :: pair (rootCall (pair context (pair degree.bits (magnitude ::
        cursor.bits))))
        frame := by
  simp only [endpointResultAction, endpointResultFrame, resultFields, resultPayload,
    phasedRecordPayload_spec, List.cons_append, List.nil_append, List.drop_succ_cons,
      List.drop_zero,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, pairFst_pair,
    pairSnd_pair, Nat.fromBitsLE_bits, Bool.and_eq_true, decide_eq_true_eq]

/-- On a reply the controller continues the scan only for a zero bit in its magnitude test. -/
theorem endpointResultResume_spec (context : List Bool) (degree limit cursor : ℕ)
    (done scanning magnitude value reply : Bool) :
    let frame := endpointResultFrame context degree limit cursor done scanning magnitude value
    let scan := scanning && !reply
    endpointResultResume (pair frame [reply]) =
      endpointResultFrame context degree limit (if scan then cursor + 1 else 0) (!scanning) scan
        scan reply := by
  cases scanning <;> cases reply <;>
    simp [endpointResultResume, endpointResultFrame, resultFields, resultPayload,
      phasedRecordPayload_spec, replacePhasePayload_spec, Nat.fromBitsLE_bits]

end Sandwich
