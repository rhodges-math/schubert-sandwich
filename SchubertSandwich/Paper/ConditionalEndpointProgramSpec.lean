import SchubertSandwich.Paper.ConditionalEndpointProgram

/-! # The three scan tags select their exact local subroutines -/

namespace Sandwich

open Complexity RelativizedClasses

section

variable {q r : ℕ} (elimination : TM q) (roots : TM r) (b : Polynomial ℕ)
    (geometry : ℕ) (allow : List Bool → ℕ) (constant power : ℕ) (A : Set ℕ)

local notation "program" =>
  OracleRecordProgram.withOracle (endpointProgram elimination roots b geometry allow constant
    power) A

/-- Startup dispatches to the compact endpoint input parser. -/
theorem endpointProgram_boot :
    (endpointProgram elimination roots b geometry allow constant power).stepOnFalse.boot =
      endpointProgramBoot b geometry := rfl

/-- The stack uses the same binary rank for all three main scans. -/
theorem endpointProgram_index : (program).index = phasedRecordIndex := rfl

/-- A main-frame action makes no physical membership query. -/
theorem endpointProgram_mainAction (payload : List Bool) :
    (program).action (phasedRecordFrame true true 0 payload) =
      endpointProgramAction elimination roots b allow constant power
        (phasedRecordFrame true true 0 payload) :=
  endpointStack_action b elimination roots (endpointProgramBoot b geometry)
    (endpointRootLiteralCall elimination b allow)
    (endpointProgramAction elimination roots b allow constant power) endpointProgramResume A
    true true rfl 0 payload

/-- A main-frame continuation reads its local tag and the returned bit. -/
theorem endpointProgram_mainResume (payload : List Bool) (bit : Bool) :
    let saved := pair (phasedRecordFrame true true 0 payload) [bit]
    (program).resume saved = endpointProgramResume saved := by
  exact phasedResumeDispatch_spec (fun _ => [])
    (virtualPhaseResume elimination) (virtualPhaseResume roots) endpointProgramResume true true
    0 payload bit

end

/-- All local actions of the physical endpoint controller use polynomial-time transforms. -/
theorem endpointProgram_mem_FP {q r : ℕ} (elimination : TM q) (roots : TM r) (b : Polynomial ℕ)
    (geometry : ℕ) {allow : List Bool → ℕ} (hallow : UnaryFn allow) (constant power : ℕ) :
    let p := endpointProgram elimination roots b geometry allow constant power
    p.stepOnFalse.boot ∈ FP ∧ p.stepOnFalse.action ∈ FP ∧ p.actionOnTrue ∈ FP ∧
      p.stepOnFalse.index ∈ FP ∧ p.stepOnFalse.resume ∈ FP ∧ p.request ∈ FP :=
  endpointStack_mem_FP b elimination roots (endpointProgramBoot_mem_FP b geometry)
    (endpointRootLiteralCall_mem_FP elimination b hallow)
    (endpointProgramAction_mem_FP elimination roots b hallow constant power)
    endpointProgramResume_mem_FP

end Sandwich
