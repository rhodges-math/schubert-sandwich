import SchubertSandwich.Paper.ConditionalEndpointProgramSpec
import SchubertSandwich.Paper.ConditionalEndpointResultProof

/-! # The endpoint controller returns the requested bit after its degree scan -/

namespace Sandwich

open Complexity RelativizedClasses

variable {q k : ℕ} (elimination : TM q) (roots : TM k) (b : Polynomial ℕ)
  (geometry : ℕ) (allow : List Bool → ℕ) (rootConstant rootPower : ℕ) (A : Set ℕ)

local notation "endpointController" => OracleRecordProgram.withOracle
  (endpointProgram elimination roots b geometry allow rootConstant rootPower) A

private theorem resultController_action (context : List Bool) (degree limit cursor : ℕ)
    (done scan mode bit : Bool) :
    let frame := endpointResultFrame context degree limit cursor done scan mode bit
    (endpointController).action frame =
      endpointResultAction (endpointRootCall roots rootConstant rootPower) frame := by
  intro frame
  have tags := endpointResultFrame_tags context degree limit cursor done scan mode bit
  dsimp only [endpointResultFrame] at tags
  have action := endpointProgram_mainAction elimination roots b geometry allow rootConstant
    rootPower A
  dsimp only [frame, endpointResultFrame] at ⊢
  rw [action, endpointProgramAction]
  rw [ite_eq_left tags.1, ite_eq_left tags.2]

private theorem resultController_resume (context : List Bool) (degree limit cursor : ℕ)
    (done scan mode bit reply : Bool) :
    let request := pair (endpointResultFrame context degree limit cursor done scan mode bit) [reply]
    (endpointController).resume request = endpointResultResume request := by
  intro request
  have tags := endpointResultFrame_tags context degree limit cursor done scan mode bit
  dsimp only [endpointResultFrame] at tags
  have resume := endpointProgram_mainResume elimination roots b geometry allow rootConstant
    rootPower A
  dsimp only [request, endpointResultFrame]
  rw [resume, endpointProgramResume, pairFst_pair]
  rw [ite_eq_left tags.1, ite_eq_left tags.2]

/-- A correctly given selected-root reader implements the result phase for every digit and sign. -/
theorem endpointProgram_result_evaluates (context : List Bool)
    (factor width slot precision root degree budget : ℕ) (raw : ℤ)
    (request : DyadicBitRequest) :
    let coeff := pair context (pair factor.bits (pair width.bits slot.bits))
    let rootFields := pair precision.bits root.bits
    let metadata := pair coeff (pair rootFields request.code)
    let base := pair coeff rootFields
    let limit := (width + 1) * factor + precision + 5
    let eval := RecordEvaluatesWithin (controller := (endpointController).controller) id budget
    let child := fun mode bit => endpointRootCall roots rootConstant rootPower
      (pair base (pair degree.bits (mode :: bit.bits)))
    raw.natAbs < 2 ^ limit →
    (∀ cursor ≤ limit, ∀ done scan mode value,
      (endpointResultFrame base degree limit cursor done scan mode value).length ≤ budget) →
    ((endpointController).controller.index (child false 0) < recordPhaseRank 4 0 3 ∧
      eval (child false 0) (decide (raw < 0))) →
    (∀ j < limit, (endpointController).controller.index (child true j) < recordPhaseRank 4 0 3 ∧
      eval (child true j) (raw.natAbs.testBit j)) →
    eval (endpointFoundDegree (pair metadata degree.bits)) (request.read raw (precision + 2)) := by
  intro coeff rootFields metadata base limit eval child fits charge sign magnitude
  have erased := endpointFoundDegree_spec context factor width slot precision root degree request
  change endpointFoundDegree (pair metadata degree.bits) = _ at erased
  rw [erased]
  exact endpointResult_read endpointController (endpointRootCall roots rootConstant rootPower)
    base degree limit budget
    (resultController_action elimination roots b geometry allow rootConstant rootPower A base
      degree limit)
    (resultController_resume elimination roots b geometry allow rootConstant rootPower A base
      degree limit)
    (endpointProgram_index elimination roots b geometry allow rootConstant rootPower A)
    charge raw precision request fits sign magnitude

end Sandwich
