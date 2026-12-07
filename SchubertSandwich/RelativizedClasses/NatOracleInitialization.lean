import SchubertSandwich.RelativizedClasses.NatOracleSequence
import SchubertSandwich.RelativizedClasses.NatOracleWindowTrace
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.MachineTapeBoundaries

/-! # Starting an oracle computation from a checked work-tape initialization -/

namespace RelativizedClasses.NatOracleMachine

open Complexity Complexity.TM

/-- Prepending a bounded ordinary initialization preserves the bounded oracle decision. -/
theorem decidesBitWithin_prepend {n : ℕ} (prep : TM n) (body : NatOracleMachine n)
    (A : Set ℕ) (raw : List Bool) (value : Bool) (space : ℕ)
    (entry : MachineTapes n) (parked : entry.Parked)
    (initialization : ∃ t, prep.reachesIn t (prep.initCfg raw) (entry.atState prep.qhalt))
    (setupSpace : ∀ c, prep.reaches (prep.initCfg raw) c → c.WithinDecisionSpace raw.length space)
    (bodySpace : ∀ c, body.reaches A (entry.atState body.program.qstart) c →
      c.WithinDecisionSpace raw.length space)
    (decision : ∃ c, body.reaches A (entry.atState body.program.qstart) c ∧ body.program.halted c ∧
      c.output.cells 1 = Γ.ofBool value) :
    (prepend prep body).decidesBitWithin A raw value space := by
  let M := prepend prep body
  obtain ⟨t, setup⟩ := initialization
  obtain ⟨endCfg, arrived, halt, bit⟩ := decision
  obtain ⟨u, checked⟩ := arrived.timed
  let first := prependInitCfg prep body (prep.initCfg raw)
  let seam := prependInitCfg prep body (entry.atState prep.qhalt)
  let ready := prependBodyCfg prep body (entry.atState body.program.qstart)
  let done := prependBodyCfg prep body endCfg
  have head : M.WindowTrace A raw.length space t first seam :=
    WindowTrace.ofOrdinary (prependInitCfg prep body)
      (fun h => by
        rw [step_ordinary M A _ rfl]
        exact seqTM_phase1_step prep body.program h) setup (fun h => setupSpace _ h)
  have transfer : M.step A seam = some ready := by
    have h := prepend_transition prep body A (c := entry.atState prep.qhalt) rfl
    have eq := entry.advanceMarkers_eq parked
    change M.step A seam = some (prependBodyCfg prep body (entry.advanceMarkers.atState
      body.program.qstart)) at h
    rwa [eq] at h
  have middle := WindowTrace.one transfer (setupSpace _ (TM.reaches_of_reachesIn setup))
    (bodySpace _ .refl)
  have tail : M.WindowTrace A raw.length space u ready done := by
    have run : body.WindowTrace A raw.length space u (entry.atState body.program.qstart) endCfg :=
      ⟨checked, by intro s hs c h; exact bodySpace c h.reaches⟩
    exact run.map (prependBodyCfg prep body) (fun h => prepend_bodyStep prep body A h) (fun h => h)
  have full := (head.trans middle).trans tail
  have stopped : M.program.halted done := congrArg Sum.inr halt
  exact ⟨fun _ h => full.complete stopped h, done, full.1.reaches, stopped, bit⟩

end RelativizedClasses.NatOracleMachine
