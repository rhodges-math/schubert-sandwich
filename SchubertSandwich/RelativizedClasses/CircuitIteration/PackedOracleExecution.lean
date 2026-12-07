import SchubertSandwich.RelativizedClasses.CircuitIteration.PackedOracleRoundProof

/-! # The finite oracle round realizes the packed-word update -/

namespace RelativizedClasses.CircuitIteration.PackedOracleTransforms

open Complexity Complexity.TM NatOracleMachine

variable {query : List Bool → List Bool} {advance : Bool → List Bool → List Bool}

/-- An empty address skips the membership step and selects the no continuation. -/
noncomputable def packedReply (A : Set ℕ) (address : List Bool) : Bool := by
  classical
  exact !address.isEmpty && decide (Nat.fromBitsLE address.reverse ∈ A)

private theorem branchCfg_within {n : ℕ} (prep yes no : TM n) (reply : Bool)
    {c : Cfg n (if reply then yes else no).Q} {inputLength space : ℕ}
    (h : c.WithinDecisionSpace inputLength space) :
    (branchCfg prep yes no reply c).WithinDecisionSpace inputLength space := by
  cases reply <;> exact h

/-- The per-round tape contract applies to each fixed request and its own membership answer. -/
theorem round_run (op : PackedOracleTransforms query advance) (A : Set ℕ)
    (input word : List Bool) (cap : ℕ) (pos : 1 ≤ cap)
    (wordFit : word.length ≤ cap)
    (queryTime : 1 + op.request.timeBound.eval word.length ≤ cap)
    (queryFit : (query word).length + 1 ≤ cap)
    (nextTime : 1 + (op.update (packedReply A (query word))).timeBound.eval word.length ≤ cap)
    (nextFit : (advance (packedReply A (query word)) word).length + 1 ≤ cap) :
    let next := advance (packedReply A (query word)) word
    ∃ t, 0 < t ∧ op.round.WindowTrace A input.length (op.roundSpace cap) t
      ((op.boundary input word cap).atState op.round.program.qstart)
      ((op.boundary input next cap).atState op.round.program.qhalt) := by
  classical
  let reply := packedReply A (query word)
  let next := advance reply word
  let last := op.boundary input next cap
  let prep := transformRegisterTM op.request op.requestSlots op.queryTape
  let yes := op.continuation true
  let no := op.continuation false
  obtain ⟨asked, queried, ap, am, af, ai, ao, state, queryWord, keep⟩ :=
    op.request_run input word cap pos wordFit queryTime queryFit
  obtain ⟨t, runPrep⟩ := queried.2
  have initBound : 3 * cap + 5 ≤ op.roundSpace cap := by unfold roundSpace; nlinarith
  have dispatchBound : cap + 2 ≤ op.roundSpace cap := (by omega : cap + 2 ≤ 3 * cap + 5).trans
    initBound
  have modest : cap ≤ op.roundSpace cap := (Nat.le_add_right cap 2).trans dispatchBound
  have firstRun := WindowTrace.ofOrdinary (M := op.round) (A := A) (relabelCfg Sum.inl)
    (optionalQuery_prepareStep prep yes no op.queryTape A) runPrep
    (fun visit => (queried.mono initBound).1 _ visit)
  have queryHead : (asked.work op.queryTape).head = 1 := by rw [queryWord]; rfl
  have queryWritten : (asked.work op.queryTape).HasOutput (query word) :=
    queryWord ▸ registerWord_output _
  have dispatch := optionalQuery_dispatch prep yes no op.queryTape A
    (asked.atState prep.qhalt) rfl ap.1 ap.2.1 ap.2.2 queryHead (query word) queryWritten
  let dispatchTime := if (query word).isEmpty then 1 else 2
  have askedHead : asked.input.head ≤ input.length + 1 := by rw [ai]; change 1 ≤ _; omega
  have askedOutput : asked.output.head = 1 := by rw [ao]; rfl
  have dispatchRun := (WindowTrace.fromHeadBound (extra := 2) dispatch
    (MachineTapes.within _ af askedHead askedOutput) (by split <;> decide)).mono dispatchBound
  let follow := if reply then yes else no
  have chooses : op.continuation reply = follow := by
    dsimp only [follow, yes, no]
    cases reply <;> rfl
  have runNext : WorkspaceBetween follow asked last input.length (op.roundSpace cap) :=
    chooses ▸ op.continuation_run input word cap pos wordFit asked ap am af ai ao state keep
      reply nextTime nextFit
  obtain ⟨u, runFollow⟩ := runNext.2
  let embed := branchCfg prep yes no reply
  have nextRun := WindowTrace.ofOrdinary (M := op.round) (A := A)
    (inputLength := input.length) (space := op.roundSpace cap) embed
    (fun h => optionalQuery_continueStep prep yes no op.queryTape A reply _ _ h) runFollow
    (fun visit => branchCfg_within prep yes no reply (runNext.1 _ visit))
  have lp := (op.boundary_markers input next cap).1
  have lf := op.boundary_fits input next pos (Nat.le_of_succ_le nextFit)
  have bound : (last.atState follow.qhalt).WithinDecisionSpace input.length (op.roundSpace cap) :=
    decisionWindow_mono (MachineTapes.within last lf (by change 1 ≤ _; omega) rfl) modest
  have exit := optionalQuery_exitStep prep yes no op.queryTape A reply (last.atState follow.qhalt)
    rfl lp.1 lp.2.1 lp.2.2
  have exitRun := WindowTrace.one (M := op.round) (A := A) exit
    (branchCfg_within prep yes no reply bound) (by exact bound)
  refine ⟨t + dispatchTime + u + 1, by omega, ?_⟩
  exact ((firstRun.trans dispatchRun).trans nextRun).trans exitRun

end RelativizedClasses.CircuitIteration.PackedOracleTransforms
