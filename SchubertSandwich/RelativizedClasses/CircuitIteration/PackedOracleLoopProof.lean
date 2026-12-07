import SchubertSandwich.RelativizedClasses.CircuitIteration.PackedOracleExecution
import SchubertSandwich.RelativizedClasses.CircuitIteration.OracleLoopTime

/-! # Evaluate a bounded sequence of packed oracle rounds -/

namespace RelativizedClasses.CircuitIteration.PackedOracleTransforms

open Complexity Complexity.TM NatOracleMachine

variable {query : List Bool → List Bool} {advance : Bool → List Bool → List Bool}

/-- A packed orbit with bounded frames runs in one fixed work window, independently of the
number of frames or membership queries. -/
theorem loop_run (op : PackedOracleTransforms query advance) (A : Set ℕ) (input : List Bool)
    (word : ℕ → List Bool) (cap last : ℕ) (pos : 1 ≤ cap)
    (step : ∀ j ≤ last, word (j + 1) = advance (packedReply A (query (word j))) (word j))
    (length : ∀ j ≤ last + 1, (word j).length + 1 ≤ cap)
    (queryTime : ∀ j ≤ last, 1 + op.request.timeBound.eval (word j).length ≤ cap)
    (queryFit : ∀ j ≤ last, (query (word j)).length + 1 ≤ cap)
    (nextTime : ∀ j ≤ last,
      1 + (op.update (packedReply A (query (word j)))).timeBound.eval (word j).length ≤ cap)
    (active : ∀ j < last, ∃ tail, word (j + 1) = false :: tail)
    (answer : Bool) (finished : word (last + 1) = finalWord answer) :
    let entry := (op.boundary input (word 0) cap).atState op.loop.program.qstart
    (∀ c, op.loop.reaches A entry c → c.WithinDecisionSpace input.length (op.roundSpace cap + 2)) ∧
      ∃ endCfg, op.loop.reaches A entry endCfg ∧ op.loop.program.halted endCfg ∧
        endCfg.output.cells 1 = Γ.ofBool answer := by
  let frame (j : ℕ) := op.boundary input (word j) cap
  let entry (j : ℕ) := (frame j).atState op.loop.program.qstart
  let stop (j : ℕ) := (frame (j + 1)).atState op.round.program.qhalt
  let embed := wrapBody op.round.program op.stateTape
  have moderate : cap ≤ op.roundSpace cap + 2 := by unfold roundSpace; nlinarith
  have boundaryFit (j : ℕ) (hj : j ≤ last + 1) {Q : Type} (state : Q) :
      ((frame j).atState state).WithinDecisionSpace input.length cap :=
    MachineTapes.within _ (op.boundary_fits input (word j) pos (by have := length j hj; omega))
      (by change 1 ≤ _; omega) rfl
  have rounds (j : ℕ) (hj : j ≤ last) :
      ∃ t, op.loop.WindowTrace A input.length (op.roundSpace cap + 2) t (entry j)
        (embed (stop j)) := by
    have len := length (j + 1) (by omega)
    rw [step j hj] at len
    obtain ⟨t, _, run⟩ := op.round_run A input (word j) cap pos
      (by have := length j (by omega); omega) (queryTime j hj) (queryFit j hj) (nextTime j hj) len
    rw [← step j hj] at run
    have lifted := WindowTrace.map (N := op.loop) (B := A) run embed
      (fun h => parkedOracleLoop_bodyStep op.round op.stateTape A h) (fun h => h)
    exact ⟨t, lifted.mono (Nat.le_add_right _ _)⟩
  have register (j : ℕ) : (frame j).work op.stateTape = registerWord (word j) := by
    simp [frame, boundary]
  have prefixes (j : ℕ) (hj : j < last) :
      ∃ t, op.loop.WindowTrace A input.length (op.roundSpace cap + 2) t (entry j) (entry (j + 1))
        := by
    obtain ⟨t, run⟩ := rounds j hj.le
    obtain ⟨tail, ht⟩ := active j hj
    have parked := (op.boundary_markers input (word (j + 1)) cap).1
    have flag : ((stop j).work op.stateTape).read ≠ Γ.one := by
      change ((frame (j + 1)).work op.stateTape).read ≠ _
      rw [register, ht]
      change Γ.zero ≠ Γ.one
      decide
    have restart := parkedOracleLoop_restart op.round op.stateTape A rfl
      parked.1 parked.2.1 parked.2.2 flag
    exact ⟨t + 1, run.trans (WindowTrace.one restart
      (decisionWindow_mono (boundaryFit (j + 1) (by omega) _) moderate)
      (decisionWindow_mono (boundaryFit (j + 1) (by omega) _) moderate))⟩
  have allPrefix : ∀ j ≤ last, ∃ t,
      op.loop.WindowTrace A input.length (op.roundSpace cap + 2) t (entry 0) (entry j) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, .zero, ?_⟩
      intro u hu c trace
      rw [Nat.eq_zero_of_le_zero hu] at trace
      cases trace
      exact decisionWindow_mono (boundaryFit 0 (by omega) _) moderate
    | succ j ih =>
      intro hj
      obtain ⟨t, run⟩ := ih (by omega)
      obtain ⟨u, lastRound⟩ := prefixes j (by omega)
      exact ⟨t + u, run.trans lastRound⟩
  have parked := (op.boundary_markers input (word (last + 1)) cap).1
  have flag : ((stop last).work op.stateTape).read = Γ.one := by
    change ((frame (last + 1)).work op.stateTape).read = _
    rw [register, finished]
    rfl
  have head : ((stop last).work op.stateTape).head = 1 := by
    change ((frame (last + 1)).work op.stateTape).head = _
    rw [register]
    rfl
  have bit : ((stop last).work op.stateTape).cells 2 = Γ.ofBool answer := by
    change ((frame (last + 1)).work op.stateTape).cells 2 = _
    rw [register, finished]
    rfl
  obtain ⟨done, tailTrace, doneHalt, doneBit⟩ := parkedOracleLoop_finish op.round op.stateTape A rfl
    parked.1 parked.2.1 parked.2.2 head rfl flag answer bit
  have tailRun := WindowTrace.fromHeadBound tailTrace
    (decisionWindow_mono (boundaryFit (last + 1) (by omega) _) (by unfold roundSpace; nlinarith :
      cap ≤ op.roundSpace cap)) (Nat.le_refl 2)
  obtain ⟨_, prior⟩ := allPrefix last le_rfl
  obtain ⟨_, finalRound⟩ := rounds last le_rfl
  have run := (prior.trans finalRound).trans tailRun
  exact ⟨fun _ visit => run.complete doneHalt visit, done, run.1.reaches, doneHalt, doneBit⟩

end RelativizedClasses.CircuitIteration.PackedOracleTransforms
