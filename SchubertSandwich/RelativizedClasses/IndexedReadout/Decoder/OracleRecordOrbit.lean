import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.OracleRecordProgram
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BoundedRecordEvaluation
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordWordExecution
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordWordController
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.PhasedRecordProgram

/-! # Bounded packed orbits of the recursive oracle controller -/

noncomputable section

namespace RelativizedClasses.OracleRecordProgram

open Complexity CircuitIteration PackedOracleTransforms Function

/-- The packed trace begins with the raw request and ends with one verified output bit. -/
def PackedDecidesWithin (p : OracleRecordProgram) (A : Set ℕ) (input : List Bool)
    (answer : Bool) (width : ℕ) : Prop :=
  ∃ (word : ℕ → List Bool) (last : ℕ), word 0 = pair [] input ∧
    (∀ j < last, word (j + 1) = recordWordRound (p.withOracle A) (word j)) ∧
    (∀ j ≤ last, (word j).length ≤ width) ∧
    (∀ j < last, ∃ tail, word j = false :: tail) ∧ word last = finalWord answer

/-- A bound on a packed trace can be enlarged without changing the execution. -/
theorem PackedDecidesWithin.mono {p : OracleRecordProgram} {A : Set ℕ}
    {input : List Bool} {answer : Bool} {width budget : ℕ}
    (run : p.PackedDecidesWithin A input answer width) (le : width ≤ budget) :
    p.PackedDecidesWithin A input answer budget := by
  obtain ⟨word, last, first, step, length, active, finish⟩ := run
  exact ⟨word, last, first, step, fun j hj => (length j hj).trans le, active, finish⟩

private theorem normalized_round (p : RecordWordProgram) (word : List Bool) :
    recordWordRound p.normalized word = recordWordRound p word := by
  unfold recordWordRound
  by_cases done : word[0]?.getD false = true
  · simp only [ite_eq_left done]
  by_cases boot : word[1]?.getD false = true
  · simp only [ite_eq_right done, ite_eq_left boot, RecordWordProgram.normalized]
    rfl
  simp only [ite_eq_right done, ite_eq_right boot]
  let action := p.action (pairFst (word.drop 2))
  change dispatchRecordWord p.normalized (canonicalRecordAction action) _ =
    dispatchRecordWord p action _
  by_cases next : action[0]?.getD false = true
  · simp [canonicalRecordAction, RecordAction.decode, RecordAction.code, dispatchRecordWord, next]
  by_cases request : action[1]?.getD false = true
  · simp [canonicalRecordAction, RecordAction.decode, RecordAction.code, dispatchRecordWord,
      next, request, RecordWordProgram.normalized]
  · simp [canonicalRecordAction, RecordAction.decode, RecordAction.code, dispatchRecordWord,
      next, request, RecordWordProgram.normalized]

/-- An admitted packed run consumes one boot round followed by the verified record steps. -/
theorem boundedOrbit (p : OracleRecordProgram) (A : Set ℕ) {input frame : List Bool} {answer : Bool}
    {width records phases : ℕ} (boot : p.stepOnFalse.boot input = true :: frame)
    (run : RecordEvaluatesWithin (controller := (p.withOracle A).controller) id width frame answer)
    (rank : (p.withOracle A).controller.index frame < records * phases) :
    ∃ (word : ℕ → List Bool) (last : ℕ), word 0 = pair [] input ∧
      (∀ j ≤ last, word (j + 1) = recordWordRound (p.afterReply
        (packedReply A (p.packedRequest (word j)))) (word j)) ∧
      (∀ j ≤ last + 1, (word j).length ≤ max (input.length + 2)
        ((records + 1) * (phases * (2 * width + 2) + 2))) ∧
      (∀ j < last, ∃ tail, word (j + 1) = false :: tail) ∧ word (last + 1) = finalWord answer := by
  let program := p.withOracle A
  let stack (j : ℕ) := program.controller.advance^[j] (.running frame [])
  let word : ℕ → List Bool
    | 0 => pair [] input
    | j + 1 => (stack j).code id
  obtain ⟨last, finished, active⟩ := run.evaluates.firstFinish
  change stack last = .finished answer at finished
  refine ⟨word, last, rfl, ?_, ?_, ?_, ?_⟩
  · intro j _
    rw [p.packedAdvance_oracle]
    cases j with
    | zero => exact (recordWordRound_seed id program boot).symm
    | succ j =>
      change (stack (j + 1)).code id = recordWordRound program ((stack j).code id)
      rw [← normalized_round, recordWordRound_code program.controller id program.normalized (fun _
        => rfl) (fun _ => rfl)
        (fun _ _ => rfl)]
      have step : stack (j + 1) = program.controller.advance (stack j) :=
        iterate_succ_apply' _ _ _
      rw [step]
  · intro j _
    cases j with
    | zero => simp only [word, pair_length, List.length_nil, Nat.mul_zero, Nat.zero_add,
      Nat.add_comm]
              exact le_max_left _ _
    | succ j => exact (run.stack_length rank j).trans (le_max_right _ _)
  · intro j hj
    cases h : stack j with
    | finished bit => exact (active j hj bit h).elim
    | running frame saved =>
      change ∃ tail, (stack j).code id = false :: tail
      rw [h]
      exact ⟨_, rfl⟩
  · exact congrArg (fun s : RecordStack (List Bool) => s.code id) finished

/-- A finite bounded record evaluation yields the same finite bounded packed trace. -/
theorem packedDecides_of_evaluates (p : OracleRecordProgram) (A : Set ℕ)
    {input frame : List Bool} {answer : Bool} {width records phases : ℕ}
    (boot : p.stepOnFalse.boot input = true :: frame)
    (run : RecordEvaluatesWithin (controller := (p.withOracle A).controller) id width frame answer)
    (rank : (p.withOracle A).controller.index frame < records * phases) :
    p.PackedDecidesWithin A input answer
      (max (input.length + 2) ((records + 1) * (phases * (2 * width + 2) + 2))) := by
  obtain ⟨word, last, boot, steps, length, active, finish⟩ := p.boundedOrbit A boot run rank
  refine ⟨word, last + 1, boot, ?_, length, ?_, finish⟩
  · intro j hj
    rw [steps j (Nat.le_of_lt_succ hj), p.packedAdvance_oracle]
  · intro j hj
    cases j with
    | zero => exact ⟨true :: input, boot⟩
    | succ j => exact active j (Nat.lt_of_succ_lt_succ hj)

/-- Rejection at boot finishes without opening a record or making a membership call. -/
theorem packedDecides_of_rejectSeed (p : OracleRecordProgram) (A : Set ℕ)
    {input : List Bool} (boot : p.stepOnFalse.boot input = [false]) :
    p.PackedDecidesWithin A input false (input.length + 2) := by
  let word (j : ℕ) := if j = 0 then pair [] input else finalWord false
  refine ⟨word, 1, rfl, ?_, ?_, ?_, rfl⟩
  · intro j hj
    have zero : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j
    exact (recordWordRound_rejectSeed (p.withOracle A) boot).symm
  · intro j _
    by_cases zero : j = 0 <;> simp [word, zero, finalWord, Nat.add_comm]
  · intro j hj
    have zero : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j
    exact ⟨true :: input, rfl⟩

end RelativizedClasses.OracleRecordProgram
