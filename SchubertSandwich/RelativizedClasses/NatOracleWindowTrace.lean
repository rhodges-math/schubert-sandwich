import SchubertSandwich.RelativizedClasses.NatOracleTime

/-! # Combining workspace certificates for pieces of a deterministic oracle run -/

namespace RelativizedClasses.NatOracleMachine

open Complexity

variable {n : ℕ} {M : NatOracleMachine n} {A : Set ℕ}

/-- An exact trace whose intermediate configurations fit the same workspace window. -/
def WindowTrace (M : NatOracleMachine n) (A : Set ℕ) (inputLength space time : ℕ)
    (first last : Cfg n M.program.Q) : Prop :=
  M.reachesIn A time first last ∧
    ∀ {u}, u ≤ time → ∀ {c}, M.reachesIn A u first c → c.WithinDecisionSpace inputLength space

/-- A no-move query consumes one transition and stays inside the same workspace window. -/
theorem WindowTrace.one {c d : Cfg n M.program.Q} {inputLength space : ℕ}
    (step : M.step A c = some d)
    (first : c.WithinDecisionSpace inputLength space)
    (last : d.WithinDecisionSpace inputLength space) :
    M.WindowTrace A inputLength space 1 c d := by
  have run : M.reachesIn A 1 c d := .step step .zero
  refine ⟨run, ?_⟩
  intro u hu e h
  cases u with
  | zero => cases h; exact first
  | succ u =>
    have he : u = 0 := by omega
    subst u
    exact run.unique h ▸ last

/-- A short trace can enlarge its workspace window by at most its transition count. -/
theorem WindowTrace.fromHeadBound {c d : Cfg n M.program.Q} {inputLength space extra t : ℕ}
    (trace : M.reachesIn A t c d) (init : c.WithinDecisionSpace inputLength space)
    (short : t ≤ extra) : M.WindowTrace A inputLength (space + extra) t c d := by
  refine ⟨trace, ?_⟩
  intro u hu _ path
  obtain ⟨hi, ho, hw⟩ := path.head_le
  exact ⟨⟨fun i => by have := hw i; have := init.1.1 i; omega,
    by have := init.1.2; omega⟩, by have := init.2; omega⟩

/-- Increase a checked trace's workspace allowance. -/
theorem WindowTrace.mono {c d : Cfg n M.program.Q} {inputLength space larger t : ℕ}
    (trace : M.WindowTrace A inputLength space t c d) (fits : space ≤ larger) :
    M.WindowTrace A inputLength larger t c d := by
  refine ⟨trace.1, ?_⟩
  intro u hu _ path
  have h := trace.2 hu path
  exact ⟨⟨fun i => (h.1.1 i).trans fits, by have := h.1.2; omega⟩, by have := h.2; omega⟩

/-- Two traces with a common seam compose in the same space. -/
theorem WindowTrace.trans {inputLength space t u : ℕ} {c d e : Cfg n M.program.Q}
    (left : M.WindowTrace A inputLength space t c d)
    (right : M.WindowTrace A inputLength space u d e) :
    M.WindowTrace A inputLength space (t + u) c e := by
  refine ⟨left.1.trans right.1, ?_⟩
  intro s hs finish run
  by_cases here : s ≤ t
  · exact left.2 here run
  · exact right.2 (by omega : s - t ≤ u) (left.1.prefix run (by omega))

/-- An embedded trace preserves workspace when its mapping keeps the input, work and output
head bounds. -/
theorem WindowTrace.map {k inputLength space t : ℕ} {N : NatOracleMachine k} {B : Set ℕ}
    {c d : Cfg n M.program.Q} (run : M.WindowTrace A inputLength space t c d)
    (embed : Cfg n M.program.Q → Cfg k N.program.Q)
    (hstep : ∀ {c d}, M.step A c = some d → N.step B (embed c) = some (embed d))
    (hspace : ∀ {e}, e.WithinDecisionSpace inputLength space →
      (embed e).WithinDecisionSpace inputLength space) :
    N.WindowTrace B inputLength space t (embed c) (embed d) := by
  refine ⟨run.1.map embed hstep, ?_⟩
  intro s hs finish path
  obtain ⟨middle, trace⟩ := run.1.take s hs
  have same := (trace.map embed hstep).unique path
  exact same ▸ hspace (run.2 hs trace)

private theorem ordinaryTrace_take {k : ℕ} {program : TM k} {t : ℕ} {c d : Cfg k program.Q}
    (trace : program.reachesIn t c d) (s : ℕ) (fits : s ≤ t) :
    ∃ e, program.reachesIn s c e := by
  induction trace generalizing s with
  | zero =>
    rw [Nat.eq_zero_of_le_zero fits]
    exact ⟨_, .zero⟩
  | step action _ ih =>
    cases s with
    | zero => exact ⟨_, .zero⟩
    | succ s =>
      obtain ⟨e, path⟩ := ih s (Nat.le_of_succ_le_succ fits)
      exact ⟨e, .step action path⟩

private theorem ordinaryTrace_embed {k : ℕ} {program : TM k}
    (embed : Cfg k program.Q → Cfg n M.program.Q)
    (hstep : ∀ {c d}, program.step c = some d → M.step A (embed c) = some (embed d))
    {t : ℕ} {c d : Cfg k program.Q} (trace : program.reachesIn t c d) :
    M.reachesIn A t (embed c) (embed d) := by
  induction trace with
  | zero => exact .zero
  | step h _ ih => exact .step (hstep h) ih

/-- An ordinary tape routine preserves its window when embedded in an oracle driver. -/
theorem WindowTrace.ofOrdinary {k inputLength space t : ℕ} {program : TM k}
    (embed : Cfg k program.Q → Cfg n M.program.Q)
    (hstep : ∀ {c d}, program.step c = some d → M.step A (embed c) = some (embed d))
    {c d : Cfg k program.Q} (trace : program.reachesIn t c d)
    (fits : ∀ {e}, program.reaches c e → (embed e).WithinDecisionSpace inputLength space) :
    M.WindowTrace A inputLength space t (embed c) (embed d) := by
  refine ⟨ordinaryTrace_embed embed hstep trace, ?_⟩
  intro s hs finish path
  obtain ⟨e, firstPart⟩ := ordinaryTrace_take trace s hs
  have same := (ordinaryTrace_embed embed hstep firstPart).unique path
  exact same ▸ fits (TM.reaches_of_reachesIn firstPart)

/-- Once a trace reaches the halt state, every reachable configuration has the stated space. -/
theorem WindowTrace.complete {inputLength space t : ℕ} {c d : Cfg n M.program.Q}
    (run : M.WindowTrace A inputLength space t c d) (halt : M.program.halted d)
    {e : Cfg n M.program.Q} (visits : M.reaches A c e) : e.WithinDecisionSpace inputLength space
      := by
  obtain ⟨u, trace⟩ := visits.timed
  by_cases here : u ≤ t
  · exact run.2 here trace
  · have beyond := run.1.prefix trace (by omega : t ≤ u)
    obtain ⟨j, eq⟩ : ∃ j, u - t = j + 1 := ⟨u - t - 1, by omega⟩
    rw [eq] at beyond
    cases beyond with
    | step step _ =>
      rw [step_halted halt] at step
      cases step

end RelativizedClasses.NatOracleMachine
