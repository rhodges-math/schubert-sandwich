import SchubertSandwich.Paper.ConditionalEndpointCursorCalls
import SchubertSandwich.Paper.ConditionalEndpointInputFields
import SchubertSandwich.Paper.ConditionalEndpointMachineResources
import SchubertSandwich.Paper.ConditionalEndpointFrameBound
import SchubertSandwich.Paper.ConditionalEndpointResult
import SchubertSandwich.Paper.ConditionalEndpointStack
import SchubertSandwich.Paper.ConditionalDecoder.TargetMachinePivot

/-! # The boot packet and the three local scans of the endpoint machine -/

noncomputable section

namespace Sandwich

open Complexity RelativizedClasses

/-- Pivot selection and the two output bounds give the start of the padded presence scan. -/
def endpointProgramBoot (b : Polynomial ℕ) (geometry : ℕ) (x : List Bool) : List Bool :=
  let source := endpointMachineSource x
  let start := (endpointMachineIndex 0 x).bits
  let pivot := pairFst (targetMachineScoreRead source start)
  let context := pair source (pair start pivot)
  let factor := endpointMachineFactor b geometry source
  let width := endpointMachineWidth b source
  let root := pair (endpointMachinePrecision b source).bits (endpointMachineIndex 2 x).bits
  let metadata := pair context (pair factor.bits (pair width.bits (pair root
    (endpointMachineBitRequest x))))
  if endpointRequestLength (endpointMachinePrecision b source)
      (endpointMachineNumeratorWidth b geometry source) < (endpointMachineBitRequest x).length then
    [false]
  else true :: endpointPresenceFrame 0 (factor * factor) 0 (endpointMachineIndex 1 x) metadata false

attribute [local irreducible] endpointMachineSource endpointMachineFactor endpointMachineWidth
  endpointMachinePrecision endpointMachineIndex endpointMachineBitRequest targetMachineScoreRead in
/-- Boot computes the pivot without reading a single table bit. -/
theorem endpointProgramBoot_mem_FP (b : Polynomial ℕ) (geometry : ℕ) :
    endpointProgramBoot b geometry ∈ FP := by
  let src := endpointMachineSource_mem_FP
  let start := endpointMachineIndex_directory 0
  let j := mem_FP_comp (targetMachineScoreRead_mem_FP src start) pairFst_mem_FP
  let context := mem_FP_pair src (mem_FP_pair start j)
  let factor := (endpointMachineFactor_directory b geometry).comp src
  let width := (endpointMachineWidth_directory b).comp src
  let precision := (endpointMachinePrecision_directory b).comp src
  let root := mem_FP_pair precision (endpointMachineIndex_directory 2)
  let data := mem_FP_pair context (mem_FP_pair factor (mem_FP_pair width
    (mem_FP_pair root endpointMachineBitRequest_mem_FP)))
  have body := Cobham.appendFn_mem_FP (constFn_mem_FP [true])
    (endpointPresenceFrame_mem_FP (factor.mul factor) (endpointMachineIndex_directory 1) data)
  exact FPPred.ite_mem_FP (FPPred.lt ((endpointMachineRequestLength_unary b geometry).comp src)
    (UnaryFn.length endpointMachineBitRequest_mem_FP)) (constFn_mem_FP [false]) body

/-- The main phase runs the presence, degree, and result scans at the same record rank. -/
def endpointProgramAction {q r : ℕ} (elimination : TM q) (root : TM r) (b : Polynomial ℕ)
    (qeSpace : List Bool → ℕ) (rootConstant rootPower : ℕ) (frame : List Bool) : List Bool :=
  let tags := phasedRecordPayload frame
  if tags[0]?.getD false then
    if tags[1]?.getD false then endpointResultAction (endpointRootCall root rootConstant
      rootPower) frame
    else endpointPresenceAction (endpointPresenceCall elimination b qeSpace)
      endpointStartDegreeScan frame
  else degreeScanAction (endpointScanDegreeCall elimination b qeSpace) endpointFoundDegree frame

/-- Phase dispatch performs only the selected local FP action. -/
theorem endpointProgramAction_mem_FP {q r : ℕ} (elimination : TM q) (root : TM r)
    (b : Polynomial ℕ) {qeSpace : List Bool → ℕ} (hq : UnaryFn qeSpace) (rootConstant rootPower :
      ℕ) :
    endpointProgramAction elimination root b qeSpace rootConstant rootPower ∈ FP :=
  let tag (i : ℕ) := FPPred.getBit phasedRecordPayload_mem_FP (.const i)
  FPPred.ite_mem_FP (tag 0) (FPPred.ite_mem_FP (tag 1)
    (endpointResultAction_mem_FP (endpointRootCall_mem_FP root rootConstant rootPower))
    (endpointPresenceAction_mem_FP (endpointPresenceCall_mem_FP elimination b hq)
      endpointStartDegreeScan_mem_FP))
    (degreeScanAction_mem_FP (endpointScanDegreeCall_mem_FP elimination b hq)
      endpointFoundDegree_mem_FP)

/-- A reply is routed to the scan that made its request. -/
def endpointProgramResume (request : List Bool) : List Bool :=
  let tags := phasedRecordPayload (pairFst request)
  if tags[0]?.getD false then
    if tags[1]?.getD false then endpointResultResume request else endpointPresenceResume request
  else degreeScanResume request

/-- The reply uses only the saved frame, including its two local tags. -/
theorem endpointProgramResume_mem_FP : endpointProgramResume ∈ FP :=
  let tag (i : ℕ) := FPPred.getBit (mem_FP_comp (f := pairFst) (g := phasedRecordPayload)
    pairFst_mem_FP phasedRecordPayload_mem_FP) (.const i)
  FPPred.ite_mem_FP (tag 0) (FPPred.ite_mem_FP (tag 1) endpointResultResume_mem_FP
    endpointPresenceResume_mem_FP) degreeScanResume_mem_FP

/-- The endpoint program evaluates at most three saved phases above a membership leaf. -/
def endpointProgram {q r : ℕ} (elimination : TM q) (root : TM r) (b : Polynomial ℕ)
    (geometry : ℕ) (qeSpace : List Bool → ℕ) (rootConstant rootPower : ℕ) : OracleRecordProgram :=
  endpointStack b elimination root (endpointProgramBoot b geometry)
    (endpointRootLiteralCall elimination b qeSpace)
    (endpointProgramAction elimination root b qeSpace rootConstant rootPower) endpointProgramResume

end Sandwich
