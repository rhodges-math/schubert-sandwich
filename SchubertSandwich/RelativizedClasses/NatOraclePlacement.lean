import SchubertSandwich.RelativizedClasses.NatOracleWindowTrace
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.EmbeddedTapeBoundaries

/-! # Place an oracle machine on selected work tapes -/

namespace RelativizedClasses.NatOracleMachine

open Complexity

/-- The embedded machine queries the image of the same designated work tape. -/
noncomputable abbrev embedWork {small large : ℕ} (M : NatOracleMachine small)
    (slots : Fin small ↪ Fin large) : NatOracleMachine large where
  program := embedWorkTM M.program slots
  queryTape := slots M.queryTape
  queryState := M.queryState
  afterQuery := M.afterQuery

/-- Ordinary transitions preserve the ambient frame, and membership transitions read
the same contents at the new query-tape index. -/
theorem embedWork_step {small large : ℕ} (M : NatOracleMachine small) (A : Set ℕ)
    (slots : Fin small ↪ Fin large) (frame : Fin large → Tape)
    (parked : ∀ i, i ∉ Set.range slots → TM.Parked (frame i))
    (c : Cfg small M.program.Q) :
    (M.embedWork slots).step A (embedWorkCfg M.program slots frame c) =
      (M.step A c).map (embedWorkCfg M.program slots frame) := by
  classical
  by_cases query : M.queryState c.state = true
  · by_cases halt : c.state = M.program.qhalt
    · have placed : (M.embedWork slots).program.halted (embedWorkCfg M.program slots frame c) :=
        halt
      rw [step_halted halt, step_halted placed]
      rfl
    · unfold NatOracleMachine.step
      have alive : (embedWorkCfg M.program slots frame c).state ≠
          (M.embedWork slots).program.qhalt := halt
      have asks : (M.embedWork slots).queryState (embedWorkCfg M.program slots frame c).state =
          true := query
      rw [ite_eq_right alive, ite_eq_right halt, ite_eq_left asks, ite_eq_left query]
      rw [show (M.embedWork slots).queryTape = slots M.queryTape from rfl, embedWorkCfg_at]
      rfl
  · have h := Bool.eq_false_iff.mpr query
    have placed : (M.embedWork slots).queryState (embedWorkCfg M.program slots frame c).state =
        false := h
    rw [step_ordinary M A c h, step_ordinary (M.embedWork slots) A _ placed]
    exact RelativizedClasses.embedWork_step slots frame parked c

/-- An exact registered oracle run lifts through placement while charging the parked tapes. -/
theorem embedWork_run {small large inputLength space : ℕ}
    (M : NatOracleMachine small) (A : Set ℕ) (slots : Fin small ↪ Fin large)
    (frame : Fin large → Tape)
    (parked : ∀ i, i ∉ Set.range slots → TM.Parked (frame i))
    (fits : ∀ i, i ∉ Set.range slots → (frame i).head ≤ space)
    (entry : Cfg small M.program.Q) (answer : Bool)
    (bounds : ∀ c, M.reaches A entry c → c.WithinDecisionSpace inputLength space)
    (halt : ∃ c, M.reaches A entry c ∧ M.program.halted c ∧ c.output.cells 1 = Γ.ofBool answer) :
    let placed := M.embedWork slots
    let start := embedWorkCfg M.program slots frame entry
    (∀ c, placed.reaches A start c → c.WithinDecisionSpace inputLength space) ∧
    ∃ c, placed.reaches A start c ∧ placed.program.halted c ∧ c.output.cells 1 = Γ.ofBool answer
      := by
  intro placed start
  obtain ⟨ending, arrived, stopped, result⟩ := halt
  obtain ⟨time, trace⟩ := arrived.timed
  have run : M.WindowTrace A inputLength space time entry ending :=
    ⟨trace, by intro s hs c h; exact bounds c h.reaches⟩
  have localStep : ∀ {c d}, M.step A c = some d →
      placed.step A (embedWorkCfg M.program slots frame c) =
        some (embedWorkCfg M.program slots frame d) := by
    intro c d h
    rw [M.embedWork_step A slots frame parked, h, Option.map_some]
  have square : ∀ {c}, c.WithinDecisionSpace inputLength space →
      (embedWorkCfg M.program slots frame c).WithinDecisionSpace inputLength space := by
    intro c h
    refine ⟨⟨fun i => ?_, h.1.2⟩, h.2⟩
    by_cases inside : i ∈ Set.range slots
    · obtain ⟨j, rfl⟩ := inside
      rw [embedWorkCfg_at]
      exact h.1.1 j
    · rw [embedWorkCfg_outside slots frame _ inside]
      exact fits i inside
  have placedRun := run.map (N := placed) (B := A)
    (embedWorkCfg M.program slots frame) localStep (fun h => square h)
  exact ⟨fun _ h => placedRun.complete stopped h, _, placedRun.1.reaches, stopped, result⟩

end RelativizedClasses.NatOracleMachine
