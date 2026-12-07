import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordWordRound
import SchubertSandwich.RelativizedClasses.CircuitIteration.PackedOracleExecution

/-! # A bounded recursive program with external membership at its leaf frames -/

namespace RelativizedClasses

open Complexity CircuitIteration PackedOracleTransforms

/-- The same recursive controller can use a membership bit during one local transition. -/
structure OracleRecordProgram where
  /-- Ordinary parsing, continuation fields, and the branch for a false reply. -/
  stepOnFalse : RecordWordProgram
  /-- The action for the active frame when its membership bit is true. -/
  actionOnTrue : List Bool → List Bool
  /-- A frame can issue a big-endian membership query, or the empty word for an ordinary step. -/
  request : List Bool → List Bool

namespace OracleRecordProgram

/-- Only the action of the active frame can depend on the external membership reply. -/
def afterReply (p : OracleRecordProgram) (reply : Bool) : RecordWordProgram :=
  { p.stepOnFalse with action := if reply then p.actionOnTrue else p.stepOnFalse.action }

/-- The initial frame and a final verdict always skip membership. -/
def packedRequest (p : OracleRecordProgram) (word : List Bool) : List Bool :=
  if word[0]?.getD false || word[1]?.getD false then []
  else p.request (pairFst (word.drop 2))

/-- Locating an active query does not expand the suspended stack. -/
theorem packedRequest_mem_FP (p : OracleRecordProgram) (h : p.request ∈ FP) :
    p.packedRequest ∈ FP := by
  let first := FPPred.getBit id_mem_FP (UnaryFn.const 0)
  let second := FPPred.getBit id_mem_FP (UnaryFn.const 1)
  have word := mem_FP_comp (mem_FP_comp (drop_mem_FP id_mem_FP (.const 2)) pairFst_mem_FP) h
  refine mem_FP_of_eq (FPPred.ite_mem_FP (first.or second) (constFn_mem_FP []) word) fun x => ?_
  simp only [packedRequest, Bool.or_eq_true, Function.comp_apply, id_eq]

/-- Each response-specific update is an FP record step. -/
theorem packedAdvance_mem_FP (p : OracleRecordProgram) (reply : Bool)
    (boot : p.stepOnFalse.boot ∈ FP) (no : p.stepOnFalse.action ∈ FP)
    (yes : p.actionOnTrue ∈ FP) (index : p.stepOnFalse.index ∈ FP)
    (resume : p.stepOnFalse.resume ∈ FP) :
    recordWordRound (p.afterReply reply) ∈ FP := by
  cases reply
  · exact recordWordRound_mem_FP _ boot no index resume
  · exact recordWordRound_mem_FP _ boot yes index resume

/-- The abstract controller uses the exact membership answer when checking a run. -/
noncomputable def withOracle (p : OracleRecordProgram) (A : Set ℕ) : RecordWordProgram :=
  { p.stepOnFalse with action := fun frame =>
      (p.afterReply (packedReply A (p.request frame))).action frame }

/-- One packed round with a real oracle agrees with the abstract recursive controller. -/
theorem packedAdvance_oracle (p : OracleRecordProgram) (A : Set ℕ) (word : List Bool) :
    recordWordRound (p.afterReply (packedReply A (p.packedRequest word))) word =
      recordWordRound (p.withOracle A) word := by
  unfold recordWordRound
  by_cases h₀ : word[0]?.getD false = true
  · simp only [ite_eq_left h₀]
  by_cases h₁ : word[1]?.getD false = true
  · simp only [ite_eq_right h₀, ite_eq_left h₁, afterReply, withOracle]
    rfl
  have query : p.packedRequest word = p.request (pairFst (word.drop 2)) := by
    simp only [packedRequest, Bool.or_eq_true, h₀, h₁, or_self, ite_false, Bool.false_eq_true]
  simp only [ite_eq_right h₀, ite_eq_right h₁, query, dispatchRecordWord, withOracle, afterReply]
  rfl

end OracleRecordProgram

end RelativizedClasses
