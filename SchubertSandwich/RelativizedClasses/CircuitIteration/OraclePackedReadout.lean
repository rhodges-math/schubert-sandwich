import SchubertSandwich.RelativizedClasses.CircuitIteration.PackedOracleCapacity
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.OracleRecordOrbit

/-! # Physical executions of bounded packed oracle decisions -/

namespace RelativizedClasses.CircuitIteration.PackedOracleTransforms

open Complexity NatOracleMachine

/-- A verified packed decision gives an execution from its parked physical registers. -/
theorem loop_packedDecision (p : OracleRecordProgram)
    (op : PackedOracleTransforms p.packedRequest (fun reply => recordWordRound (p.afterReply
      reply)))
    (A : Set ℕ) {input : List Bool} {answer : Bool} {bound : ℕ}
    (run : p.PackedDecidesWithin A input answer bound) :
    let cap := op.capacity bound
    let entry := (op.boundary input (pair [] input) cap).atState op.loop.program.qstart
    (∀ c, op.loop.reaches A entry c → c.WithinDecisionSpace input.length (op.roundSpace cap + 2)) ∧
      ∃ endCfg, op.loop.reaches A entry endCfg ∧ op.loop.program.halted endCfg ∧
        endCfg.output.cells 1 = Γ.ofBool answer := by
  obtain ⟨word, last, first, step, length, active, finish⟩ := run
  cases last with
  | zero =>
    rw [first] at finish
    cases finish
  | succ last =>
    have step' (j : ℕ) (hj : j ≤ last) : word (j + 1) =
        recordWordRound (p.afterReply (packedReply A (p.packedRequest (word j)))) (word j) := by
      rw [p.packedAdvance_oracle]
      exact step j (Nat.lt_succ_of_le hj)
    have live (j : ℕ) (hj : j < last) : ∃ tail, word (j + 1) = false :: tail := by
      exact active (j + 1) (Nat.succ_lt_succ hj)
    have physical := op.loop_run_of_length A input word bound last step' length live answer finish
    simpa only [first] using physical

end RelativizedClasses.CircuitIteration.PackedOracleTransforms
