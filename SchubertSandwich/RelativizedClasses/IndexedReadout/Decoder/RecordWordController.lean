import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordWordPSpace

/-! # Interpret the packed local actions as record steps -/

namespace RelativizedClasses

open Complexity CircuitIteration

/-- Read the action tags used by the stack machine, with a default on malformed local words. -/
def RecordAction.decode (word : List Bool) : RecordAction (List Bool) :=
  if word[0]?.getD false then .next (word.drop 2)
  else if word[1]?.getD false then .request (pairFst (word.drop 2)) (pairSnd (word.drop 2))
  else .answer (word[2]?.getD false)

/-- All three record actions are recovered from their canonical bytes. -/
theorem RecordAction.decode_code (action : RecordAction (List Bool)) :
    decode (action.code id) = action := by
  cases action <;> simp [decode, code]

/-- The concrete interpretation uses binary indices and the original resume subroutine. -/
def RecordWordProgram.controller (program : RecordWordProgram) : RecordController (List Bool) where
  localAction frame := .decode (program.action frame)
  resume saved bit := program.resume (pair saved [bit])
  index frame := Nat.fromBitsLE (program.index frame)

/-- Recode an action into the standard tag and field layout. -/
def canonicalRecordAction (word : List Bool) : List Bool :=
  (RecordAction.decode word).code id

/-- The recoding preserves next, request and answer and uses only compact field operations. -/
theorem canonicalRecordAction_mem_FP : canonicalRecordAction ∈ FP := by
  have hd := drop_mem_FP id_mem_FP (UnaryFn.const 2)
  have hn := Cobham.appendFn_mem_FP (constFn_mem_FP [true, false]) hd
  have hr := Cobham.appendFn_mem_FP (constFn_mem_FP [false, true])
    (mem_FP_pair (mem_FP_comp hd pairFst_mem_FP) (mem_FP_comp hd pairSnd_mem_FP))
  have ha := Cobham.appendFn_mem_FP (constFn_mem_FP [false, false])
    (getBit_mem_FP id_mem_FP (UnaryFn.const 2))
  refine mem_FP_of_eq
    (FPPred.ite_mem_FP (FPPred.getBit id_mem_FP (UnaryFn.const 0)) hn
      (FPPred.ite_mem_FP (FPPred.getBit id_mem_FP (UnaryFn.const 1)) hr ha)) (fun z => ?_)
  by_cases h₀ : z[0]?.getD false = true
  · simp [canonicalRecordAction, RecordAction.decode, RecordAction.code, h₀]
  · by_cases h₁ : z[1]?.getD false = true <;>
      simp [canonicalRecordAction, RecordAction.decode, RecordAction.code, h₀, h₁]

end RelativizedClasses

