import SchubertSandwich.RelativizedClasses.CircuitIteration.OracleBootRun
import SchubertSandwich.RelativizedClasses.CircuitIteration.OraclePackedReadout

/-! # A bounded header-dependent physical oracle computation -/

namespace RelativizedClasses.CircuitIteration.OracleBootLayout

open Complexity Complexity.TM NatOracleMachine PackedOracleTransforms

variable {query : List Bool → List Bool} {advance : Bool → List Bool → List Bool}
  {op : PackedOracleTransforms query advance} {bound : Polynomial ℕ}

/-- The loop can return an overlength rejection immediately from a terminal seed. -/
theorem loop_rejectSeed (p : OracleRecordProgram)
    (op : PackedOracleTransforms p.packedRequest (fun reply => recordWordRound (p.afterReply
      reply)))
    (A : Set ℕ) (input : List Bool) (limit : ℕ) (large : 2 ≤ limit) :
    let cap := op.capacity limit
    let entry := (op.boundary input (finalWord false) cap).atState op.loop.program.qstart
    (∀ c, op.loop.reaches A entry c → c.WithinDecisionSpace input.length (op.roundSpace cap + 2)) ∧
      ∃ endCfg, op.loop.reaches A entry endCfg ∧ op.loop.program.halted endCfg ∧
        endCfg.output.cells 1 = Γ.ofBool false := by
  have unchanged (reply : Bool) : recordWordRound (p.afterReply reply) (finalWord false) =
      finalWord false := rfl
  exact op.loop_run_of_length A input (fun _ => finalWord false) limit 0
    (fun _ _ => (unchanged _).symm) (fun _ _ => large) (by omega) false rfl

/-- A physical machine realizes packed endpoint decisions, rejecting immediately if the raw
request exceeds the cutoff established from its two initial fields. -/
theorem decides_from_packed (p : OracleRecordProgram)
    {op : PackedOracleTransforms p.packedRequest (fun reply => recordWordRound (p.afterReply
      reply))}
    (s : OracleBootLayout op bound) (A : Set ℕ) (rank len tail : List Bool) (answer : Bool)
    (peak : ℕ) (budget : s.BootBudget rank len tail peak) :
    let raw := pair rank (pair len tail)
    let limit := bound.eval (pair rank (pair len [])).length
    (raw.length + 2 ≤ limit → p.PackedDecidesWithin A raw answer limit) →
    (limit < raw.length + 2 → answer = false) →
    s.machine.decidesBitWithin A raw answer
      (max (3 * peak + 5) (op.roundSpace (op.capacity limit) + 2)) := by
  intro raw limit short reject
  let cap := op.capacity limit
  let active := if limit < raw.length + 2 then finalWord false else pair [] raw
  let space := max (3 * peak + 5) (op.roundSpace cap + 2)
  obtain ⟨last, boot, parked, fits, layout⟩ := s.boot_run rank len tail peak budget
  let entry := (op.boundary raw active cap).atState op.loop.program.qstart
  have loop : (∀ c, op.loop.reaches A entry c →
      c.WithinDecisionSpace raw.length (op.roundSpace cap + 2)) ∧
      ∃ endCfg, op.loop.reaches A entry endCfg ∧ op.loop.program.halted endCfg ∧
        endCfg.output.cells 1 = Γ.ofBool answer := by
    by_cases h : limit < raw.length + 2
    · have start := budget.headerSurvives
      have big : 2 ≤ limit := by
        change (pair rank (pair len [])).length ≤ limit at start
        simp only [pair_length, List.length_nil] at start
        omega
      rw [reject h]
      simpa only [entry, active, ite_eq_left h, cap] using loop_rejectSeed p op A raw limit big
    · simpa only [entry, active, ite_eq_right h, cap] using
        op.loop_packedDecision p A (short (Nat.le_of_not_gt h))
  have placed := op.loop.embedWork_run (space := space) A s.activeSlots last.work
    (fun i _ => parked.2.1 i)
    (fun i _ => (fits i).1.trans ((show peak ≤ 3 * peak + 5 by omega).trans (le_max_left _ _)))
    entry answer
    (fun c h => decisionWindow_mono (loop.1 c h) (le_max_right _ _)) loop.2
  have ready :
      embedWorkCfg op.loop.program s.activeSlots last.work entry =
        last.atState (op.loop.embedWork s.activeSlots).program.qstart := by
    exact congrArg (fun x => x.atState op.loop.program.qstart) layout.symm
  change ((∀ c, (op.loop.embedWork s.activeSlots).reaches A
      (embedWorkCfg op.loop.program s.activeSlots last.work entry) c →
        c.WithinDecisionSpace raw.length space) ∧ _) at placed
  rw [ready] at placed
  exact decidesBitWithin_prepend s.boot (op.loop.embedWork s.activeSlots) A raw answer space
    last parked boot.2 (fun c h => decisionWindow_mono (boot.1 c h) (le_max_left _ _)) placed.1
      placed.2

end RelativizedClasses.CircuitIteration.OracleBootLayout
