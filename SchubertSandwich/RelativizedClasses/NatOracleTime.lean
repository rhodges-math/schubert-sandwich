import SchubertSandwich.RelativizedClasses.NatOracleMachine

/-! # Timed runs and head bounds for natural-number oracle machines -/

namespace RelativizedClasses.NatOracleMachine

open Complexity

variable {n : ℕ} {M : NatOracleMachine n} {A : Set ℕ}

/-- An exact count of transitions, including one for each membership query. -/
inductive reachesIn (M : NatOracleMachine n) (A : Set ℕ) :
    ℕ → Cfg n M.program.Q → Cfg n M.program.Q → Prop where
  | zero : reachesIn M A 0 c c
  | step : M.step A c = some d → reachesIn M A t d e → reachesIn M A (t + 1) c e

/-- Exact run lengths add under composition. -/
theorem reachesIn.trans {t u : ℕ} {c d e : Cfg n M.program.Q}
    (left : M.reachesIn A t c d) (right : M.reachesIn A u d e) :
    M.reachesIn A (t + u) c e := by
  induction left with
  | zero => simpa only [Nat.zero_add] using right
  | step h _ ih => simpa only [Nat.succ_add] using reachesIn.step h (ih right)

/-- A fixed oracle makes the shorter of two runs an initial segment of the longer. -/
theorem reachesIn.prefix {t t' : ℕ} {c d d' : Cfg n M.program.Q}
    (left : M.reachesIn A t c d) (right : M.reachesIn A t' c d') (le : t ≤ t') :
    M.reachesIn A (t' - t) d d' := by
  induction left generalizing t' d' with
  | zero => simpa only [Nat.sub_zero] using right
  | step h prev ih =>
    obtain ⟨s, rfl⟩ : ∃ s, t' = s + 1 := ⟨t' - 1, by omega⟩
    cases right with
    | step h' rest =>
      have e := Option.some.inj (h.symm.trans h')
      cases e
      simpa only [Nat.succ_sub_succ_eq_sub] using ih rest (Nat.le_of_succ_le_succ le)

/-- A run has an intermediate configuration at each time through its length. -/
theorem reachesIn.take {t : ℕ} {c d : Cfg n M.program.Q} (run : M.reachesIn A t c d)
    (s : ℕ) (fits : s ≤ t) : ∃ e, M.reachesIn A s c e := by
  induction run generalizing s with
  | zero =>
    rw [Nat.eq_zero_of_le_zero fits]
    exact ⟨_, .zero⟩
  | step step _ ih =>
    cases s with
    | zero => exact ⟨_, .zero⟩
    | succ s =>
      obtain ⟨e, trace⟩ := ih s (Nat.le_of_succ_le_succ fits)
      exact ⟨e, .step step trace⟩

/-- Equal times from one configuration have equal endpoints. -/
theorem reachesIn.unique {t : ℕ} {c d e : Cfg n M.program.Q}
    (run : M.reachesIn A t c d) (other : M.reachesIn A t c e) : d = e := by
  have h := run.prefix other (Nat.le_refl t)
  rw [Nat.sub_self] at h
  cases h
  rfl

/-- Forget the exact length of an oracle run. -/
theorem reachesIn.reaches {t : ℕ} {c d : Cfg n M.program.Q} (h : M.reachesIn A t c d) :
    M.reaches A c d := by
  induction h with
  | zero => exact .refl
  | step h _ ih => exact ih.head h

/-- Every reachable configuration occurs at a finite exact time. -/
theorem reaches.timed {c d : Cfg n M.program.Q} (h : M.reaches A c d) :
    ∃ t, M.reachesIn A t c d := by
  induction h with
  | refl => exact ⟨0, .zero⟩
  | tail _ localStep ih =>
    obtain ⟨t, run⟩ := ih
    exact ⟨t + 1, run.trans (.step localStep .zero)⟩

/-- Map a timed oracle run into a machine that embeds its single-step transitions. -/
theorem reachesIn.map {k : ℕ} {N : NatOracleMachine k} {B : Set ℕ}
    (embed : Cfg n M.program.Q → Cfg k N.program.Q)
    (hstep : ∀ {c d}, M.step A c = some d → N.step B (embed c) = some (embed d))
    {t : ℕ} {c d : Cfg n M.program.Q} (h : M.reachesIn A t c d) :
    N.reachesIn B t (embed c) (embed d) := by
  induction h with
  | zero => exact .zero
  | step h _ ih => exact .step (hstep h) ih

/-- The program halt state has no outgoing oracle transition. -/
theorem step_halted {c : Cfg n M.program.Q} (h : M.program.halted c) : M.step A c = none := by
  classical
  unfold NatOracleMachine.step
  exact ite_eq_left h

private theorem head_step {c d : Cfg n M.program.Q} (h : M.step A c = some d) :
    d.input.head ≤ c.input.head + 1 ∧ d.output.head ≤ c.output.head + 1 ∧
      ∀ i, (d.work i).head ≤ (c.work i).head + 1 := by
  classical
  unfold NatOracleMachine.step at h
  split at h
  · cases h
  · split at h
    · cases h
      exact ⟨Nat.le_succ _, Nat.le_succ _, fun _ => Nat.le_succ _⟩
    · exact TM.head_le_start_add_of_reachesIn M.program (.step h .zero)

/-- A membership transition does not move the heads. Every other step travels at most one cell. -/
theorem reachesIn.head_le {t : ℕ} {c d : Cfg n M.program.Q} (h : M.reachesIn A t c d) :
    d.input.head ≤ c.input.head + t ∧ d.output.head ≤ c.output.head + t ∧
      ∀ i, (d.work i).head ≤ (c.work i).head + t := by
  induction h with
  | zero => simp
  | step h _ ih =>
    obtain ⟨hi, ho, hw⟩ := head_step h
    exact ⟨by have := ih.1; omega, by have := ih.2.1; omega,
      fun j => by have := hw j; have := ih.2.2 j; omega⟩

end RelativizedClasses.NatOracleMachine
