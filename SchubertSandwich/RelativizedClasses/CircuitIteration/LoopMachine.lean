import Complexitylib.Classes.P.Cobham.Internal.Iterate
import Complexitylib.Models.TuringMachine.Combinators.Internal.Window
import SchubertSandwich.RelativizedClasses.CircuitIteration.RegisterWords

/-! # A deterministic controller for packed-state iteration -/

namespace RelativizedClasses.CircuitIteration

open Complexity Complexity.TM

/-- Run a parked-state body repeatedly. A leading one on the register tape ends the iteration
and copies the next bit to the output verdict cell. This control uses no loop fuel tape. -/
def parkedLoopTM {n : ℕ} (body : TM n) (register : Fin n) : TM n where
  Q := body.Q ⊕ Bool
  qstart := Sum.inl body.qstart
  qhalt := Sum.inr true
  δ := fun q i w o => match q with
    | .inl state =>
      if state = body.qhalt then
        if w register = Γ.one then
          (.inr false, fun j => readBackWrite (w j), readBackWrite o, idleDir i,
            fun j => if j = register then Dir3.right else idleDir (w j), idleDir o)
        else allReadBack (.inl body.qstart) i w o
      else
        let a := body.δ state i w o
        (.inl a.1, a.2)
    | .inr false =>
      (.inr true, fun j => readBackWrite (w j),
        if w register = Γ.one then Γw.one else Γw.zero,
        idleDir i, fun j => idleDir (w j), idleDir o)
    | .inr true => allReadBack (.inr true) i w o
  δ_right_of_start := by
    intro q i w o
    cases q with
    | inl state =>
      dsimp only
      split
      · split
        · refine ⟨idleDir_right_of_start, ?_, idleDir_right_of_start⟩
          intro j hj
          change (if j = register then Dir3.right else idleDir (w j)) = Dir3.right
          split
          · rfl
          · exact idleDir_right_of_start hj
        · exact rightOfStart_allReadBack i w o
      · exact body.δ_right_of_start state i w o
    | inr stop =>
      cases stop <;> exact rightOfStart_allReadBack i w o

/-- The body-state embedding keeps every tape unchanged. -/
def wrapBody {n : ℕ} (body : TM n) (reg : Fin n) (c : Cfg n body.Q) :
    Cfg n (parkedLoopTM body reg).Q :=
  ⟨Sum.inl c.state, c.input, c.work, c.output⟩

private theorem parkedLoop_body_step {n : ℕ} (body : TM n) (reg : Fin n)
    {c d : Cfg n body.Q} (h : body.step c = some d) :
    (parkedLoopTM body reg).step (wrapBody body reg c) = some (wrapBody body reg d) := by
  have hne := state_ne_qhalt_of_step h
  simp only [TM.step, hne, ↓reduceIte, Option.some.injEq] at h
  subst h
  unfold TM.step
  simp only [wrapBody, parkedLoopTM, reduceCtorEq, ite_eq_right hne, ↓reduceIte]

/-- Every point of the body execution is preserved by the controller. -/
theorem parkedLoop_body_run {n : ℕ} (body : TM n) (reg : Fin n)
    {c d : Cfg n body.Q} {t : ℕ} (h : body.reachesIn t c d) :
    (parkedLoopTM body reg).reachesIn t (wrapBody body reg c) (wrapBody body reg d) :=
  reachesIn_map (wrapBody body reg) (fun _ _ => parkedLoop_body_step body reg) h

/-- A zero leading flag restarts the body without changing its parked tapes. -/
theorem parkedLoop_restart {n : ℕ} (body : TM n) (reg : Fin n)
    {c : Cfg n body.Q} (hh : body.halted c)
    (hi : Parked c.input) (hw : ∀ j, Parked (c.work j)) (ho : Parked c.output)
    (hflag : (c.work reg).read ≠ Γ.one) :
    (parkedLoopTM body reg).step (wrapBody body reg c) =
      some ⟨(parkedLoopTM body reg).qstart, c.input, c.work, c.output⟩ := by
  change c.state = body.qhalt at hh
  simp only [TM.step, wrapBody, parkedLoopTM, reduceCtorEq, ↓reduceIte, hh,
    ite_eq_right hflag, allReadBack, hi.move_idle, ho.writeAndMove_readBack_idle,
    (hw _).writeAndMove_readBack_idle]

/-- After a one leading flag, one step moves to the answer and the next writes its verdict. -/
theorem parkedLoop_finish {n : ℕ} (body : TM n) (reg : Fin n) {c : Cfg n body.Q}
    (hh : body.halted c) (hi : Parked c.input) (hw : ∀ j, Parked (c.work j))
    (ho : Parked c.output) (hhead : (c.work reg).head = 1)
    (hout : c.output.head = 1) (hflag : (c.work reg).read = Γ.one)
    (answer : Bool) (hresult : (c.work reg).cells 2 = Γ.ofBool answer) :
    ∃ endCfg, (parkedLoopTM body reg).reachesIn 2 (wrapBody body reg c) endCfg ∧
      (parkedLoopTM body reg).halted endCfg ∧ endCfg.output.cells 1 = Γ.ofBool answer := by
  let moveAnswer (j : Fin n) := if j = reg then (c.work j).move Dir3.right else c.work j
  let middle : Cfg n (parkedLoopTM body reg).Q :=
    ⟨Sum.inr false, c.input, moveAnswer, c.output⟩
  have hfirst : (parkedLoopTM body reg).step (wrapBody body reg c) = some middle := by
    change c.state = body.qhalt at hh
    simp only [TM.step, wrapBody, parkedLoopTM, reduceCtorEq, ↓reduceIte, hh,
      ite_eq_left hflag, middle, hi.move_idle, ho.writeAndMove_readBack_idle]
    congr 2
    funext j
    by_cases hj : j = reg
    · simp only [hj, ite_true, moveAnswer, Tape.writeAndMove,
        write_readBack _ (hw reg).read_ne_start]
    · simp only [moveAnswer, ite_eq_right hj, (hw j).writeAndMove_readBack_idle]
  have hwork (j : Fin n) : Parked (moveAnswer j) := by
    dsimp only [moveAnswer]
    by_cases hj : j = reg
    · rw [ite_eq_left hj]
      exact ⟨Nat.le_succ_of_le (hw j).1, (hw j).2⟩
    · rw [ite_eq_right hj]
      exact hw j
  have hread : (moveAnswer reg).read = Γ.ofBool answer := by
    simpa only [moveAnswer, ite_true, Tape.read, Tape.move, hhead] using hresult
  let endCfg : Cfg n (parkedLoopTM body reg).Q :=
    ⟨Sum.inr true, c.input, moveAnswer, c.output.write (Γ.ofBool answer)⟩
  have hsecond : (parkedLoopTM body reg).step middle = some endCfg := by
    have hdir : idleDir c.output.read = Dir3.stay := by
      rw [idleDir, ite_eq_right ho.read_ne_start]
    have hbit : (if (moveAnswer reg).read = Γ.one then Γw.one else Γw.zero).toΓ =
        Γ.ofBool answer := by
      rw [hread]
      cases answer <;> decide
    simp only [TM.step, middle, parkedLoopTM, Sum.inr.injEq, Bool.false_eq_true, ↓reduceIte,
      hi.move_idle, (hwork _).writeAndMove_readBack_idle, endCfg, hdir, hbit]
    rfl
  refine ⟨endCfg, .step hfirst (.step hsecond .zero), rfl, ?_⟩
  simp only [endCfg, Tape.write, hout, Nat.one_ne_zero, ↓reduceIte, Function.update_self]

/-- Restarting from uniformly parked configurations keeps the workspace within one round's
travel, even if the number of rounds is exponential. -/
theorem space_of_parked_rounds {n : ℕ} (machine : TM n)
    (roundStart : ℕ → Cfg n machine.Q) (last budget inputLength startSpace : ℕ)
    (hround : ∀ j < last, ∃ t, 0 < t ∧ t ≤ budget ∧
      machine.reachesIn t (roundStart j) (roundStart (j + 1)))
    (hfinal : ∃ c t, t ≤ budget ∧ machine.reachesIn t (roundStart last) c ∧ machine.halted c)
    (hpark : ∀ j ≤ last, (roundStart j).WithinDecisionSpace inputLength startSpace) :
    ∀ j ≤ last, ∀ c, machine.reaches (roundStart j) c →
      c.WithinDecisionSpace inputLength (startSpace + budget) := by
  have bounded : ∀ t : ℕ, ∀ j ≤ last, ∀ c, machine.reachesIn t (roundStart j) c →
      c.WithinDecisionSpace inputLength (startSpace + budget) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro j hj c hrun
      by_cases ht : t ≤ budget
      · have hp := hpark j hj
        obtain ⟨hi, ho, hw⟩ := head_le_start_add_of_reachesIn machine hrun
        exact ⟨⟨fun r => by have := hw r; have := hp.1.1 r; omega,
          by have := hp.1.2; omega⟩, by have := hp.2; omega⟩
      · rcases Nat.lt_or_ge j last with hlt | hge
        · obtain ⟨s, hs, hb, hpart⟩ := hround j hlt
          exact ih (t - s) (by omega) (j + 1) (by omega) c
            (reachesIn_prefix machine hpart hrun (by omega))
        · have hj' : j = last := by omega
          subst j
          obtain ⟨d, s, hb, hend, hhalt⟩ := hfinal
          have hmore := reachesIn_prefix machine hend hrun (by omega : s ≤ t)
          have hp : ∃ u, t - s = u + 1 := ⟨t - s - 1, by omega⟩
          obtain ⟨u, hu⟩ := hp
          rw [hu] at hmore
          cases hmore with
          | step hstep _ =>
            change d.state = machine.qhalt at hhalt
            simp only [TM.step, hhalt, ↓reduceIte, reduceCtorEq] at hstep
  intro j hj c h
  obtain ⟨t, ht⟩ := machine.reaches_to_reachesIn h
  exact bounded t j hj c ht

end RelativizedClasses.CircuitIteration
