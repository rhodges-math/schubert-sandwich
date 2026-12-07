import SchubertSandwich.Paper.ConditionalEndpointResult
import SchubertSandwich.Paper.ConditionalDecoder.EndpointDegreeScan
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BoundedRecordEvaluation
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordWordController

/-! # Correctness of the digit and sign reads -/

namespace Sandwich

open Complexity PolynomialSystems RelativizedClasses

private abbrev endpointResultChild (rootCall : List Bool → List Bool) (context : List Bool)
    (degree : ℕ) (mode : Bool) (cursor : ℕ) : List Bool :=
  rootCall (pair context (pair degree.bits (mode :: cursor.bits)))

section

variable (program : RecordWordProgram) (rootCall : List Bool → List Bool)
    (context : List Bool) (degree limit width : ℕ)

local notation "frame" => endpointResultFrame context degree limit
local notation "eval" => RecordEvaluatesWithin (controller := program.controller) id width
local notation "child" => endpointResultChild rootCall context degree

variable (actions : ∀ cursor done scan mode value,
    program.action (endpointResultFrame context degree limit cursor done scan mode value) =
      endpointResultAction rootCall (endpointResultFrame context degree limit cursor done scan
        mode value))
  (resumes : ∀ cursor done scan mode value reply,
    let saved := endpointResultFrame context degree limit cursor done scan mode value
    program.resume (pair saved [reply]) = endpointResultResume (pair saved [reply]))
  (index : program.index = phasedRecordIndex)
  (charge : ∀ cursor ≤ limit, ∀ done scan mode value,
    (endpointResultFrame context degree limit cursor done scan mode value).length ≤ width)

include index in
private theorem endpointResult_rank (cursor : ℕ) (done scan mode value : Bool) :
    program.controller.index (frame cursor done scan mode value) = recordPhaseRank 4 0 3 := by
  simp only [RecordWordProgram.controller, index, endpointResultFrame, phasedRecordIndex_spec,
    Bool.toNat_true]

include actions charge in
private theorem endpointResult_completed (value : Bool) : eval (frame 0 true false false value)
  value := by
  refine .answer (charge 0 (Nat.zero_le _) _ _ _ _) ?_
  change RecordAction.decode (program.action (frame 0 true false false value)) = _
  rw [actions, endpointResultAction_spec]
  rfl

include actions resumes index charge in
private theorem endpointResult_reads (cursor : ℕ) (scan mode value bit answer : Bool)
    (fits : cursor ≤ limit) (wanted : mode = true → cursor < limit)
    (earlier : program.controller.index (child mode cursor) < recordPhaseRank 4 0 3)
    (read : eval (child mode cursor) bit)
    (rest : eval (frame (if scan && !bit then cursor + 1 else 0) (!scan)
      (scan && !bit) (scan && !bit) bit) answer) : eval (frame cursor false scan mode value)
        answer := by
  let saved := frame cursor false scan mode value
  have localRequest : program.controller.localAction saved = .request (child mode cursor) saved :=
    by
    have fit : ¬(mode = true ∧ limit ≤ cursor) := fun h => (Nat.not_le_of_lt (wanted h.1)) h.2
    change RecordAction.decode (program.action (frame cursor false scan mode value)) = _
    rw [actions, endpointResultAction_spec]
    simp only [Bool.false_eq_true, ite_false, ite_eq_right fit]
    exact RecordAction.decode_code (.request (child mode cursor) saved)
  have resume : program.controller.resume saved bit =
      frame (if scan && !bit then cursor + 1 else 0) (!scan) (scan && !bit) (scan && !bit) bit := by
    change program.resume (pair (frame cursor false scan mode value) [bit]) = _
    rw [resumes, endpointResultResume_spec]
  have retainRank : program.controller.index saved = recordPhaseRank 4 0 3 :=
    endpointResult_rank program context degree limit index _ _ _ _ _
  refine .request (charge cursor fits _ _ _ _) (charge cursor fits _ _ _ _) localRequest
    (retainRank.symm ▸ earlier) rfl ?_ read ?_
  · change program.controller.index (program.controller.resume saved bit) =
        program.controller.index saved
    rw [resume, retainRank]
    exact endpointResult_rank program context degree limit index _ _ _ _ _
  · change eval (program.controller.resume saved bit) answer
    rwa [resume]

include actions charge in
private theorem endpointResult_overrun (cursor : ℕ) (atEnd : cursor = limit) (scan value : Bool) :
    eval (frame cursor false scan true value) false := by
  subst cursor
  refine .answer (charge limit le_rfl _ _ _ _) ?_
  change RecordAction.decode (program.action (frame limit false scan true value)) = _
  rw [actions, endpointResultAction_spec]
  simp only [Bool.false_eq_true, ite_false, true_and, le_refl, ite_true]
  rfl

include actions resumes index charge in
/-- Evaluate a digit using one root read if its magnitude offset is inside the represented range. -/
theorem endpointResult_digit (bits : ℕ → Bool) (address : ℕ)
    (magnitude : ∀ j < limit, program.controller.index (child true j) < recordPhaseRank 4 0 3 ∧
      eval (child true j) (bits j)) :
    eval (frame (min limit address) false false true false)
      (if address < limit then bits address else false) := by
  by_cases fits : address < limit
  · rw [ite_eq_left fits, min_eq_right fits.le]
    obtain ⟨rank, reads⟩ := magnitude address fits
    exact endpointResult_reads program rootCall context degree limit width actions resumes index
      charge
      address false true false (bits address) (bits address) fits.le (fun _ => fits) rank reads
      (endpointResult_completed program rootCall context degree limit width actions charge _)
  · rw [ite_eq_right fits, min_eq_left (Nat.le_of_not_gt fits)]
    exact endpointResult_overrun program rootCall context degree limit width actions charge limit
      rfl false false

include actions resumes index charge in
/-- The final phase returns the requested digit or the sign of the approximant. Its binary point
is `precision + 2` places from the units digit. -/
theorem endpointResult_read (raw : ℤ) (precision : ℕ) (request : DyadicBitRequest) :
    raw.natAbs < 2 ^ limit →
    (program.controller.index (child false 0) < recordPhaseRank 4 0 3 ∧
      eval (child false 0) (decide (raw < 0))) →
    (∀ j < limit, program.controller.index (child true j) < recordPhaseRank 4 0 3 ∧
      eval (child true j) (raw.natAbs.testBit j)) →
    eval (match request with
      | .sign => frame 0 false false false false
      | .digit pos =>
        match endpointDigitOffset (precision + 2) (DyadicBitRequest.digit pos).code with
        | none => frame 0 true false true false
        | some address => frame (min limit address) false false true false)
      (request.read raw (precision + 2)) := by
  intro fits sign magnitude
  cases request with
  | sign =>
    change eval (frame 0 false false false false) (decide (raw < 0))
    exact endpointResult_reads program rootCall context degree limit width actions resumes index
      charge 0 false false false (decide (raw < 0)) (decide (raw < 0)) (Nat.zero_le _) (by simp)
      sign.1 sign.2
      (endpointResult_completed program rootCall context degree limit width actions charge _)
  | digit pos =>
    have read := endpointDigitOffset_read raw pos (precision + 2)
    change eval (match endpointDigitOffset (precision + 2) (DyadicBitRequest.digit pos).code with
      | none => frame 0 true false true false
      | some address => frame (min limit address) false false true false)
      ((DyadicBitRequest.digit pos).read raw (precision + 2))
    cases offset : endpointDigitOffset (precision + 2) (DyadicBitRequest.digit pos).code with
    | none =>
      rw [offset, Option.map_none, Option.getD_none] at read
      rw [← read]
      refine .answer (charge 0 (Nat.zero_le _) true false true false) ?_
      change RecordAction.decode (program.action (frame 0 true false true false)) = _
      rw [actions, endpointResultAction_spec]
      rfl
    | some address =>
      rw [offset, Option.map_some, Option.getD_some] at read
      rw [← read]
      have value : (if address < limit then raw.natAbs.testBit address else false) =
          raw.natAbs.testBit address := by
        by_cases inside : address < limit
        · rw [ite_eq_left inside]
        · rw [ite_eq_right inside]
          exact (Nat.testBit_eq_false_of_lt (fits.trans_le (Nat.pow_le_pow_right (by decide)
            (Nat.le_of_not_gt inside)))).symm
      rw [← value]
      exact endpointResult_digit program rootCall context degree limit width actions resumes index
        charge raw.natAbs.testBit address magnitude

end

end Sandwich
