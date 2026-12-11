import SchubertSandwich.RelativizedClasses.TimedOracleIterStep
import SchubertSandwich.RelativizedClasses.TimedOracleLoop

/-! # Repeating an oracle operation until the accumulator says to stop -/

namespace RelativizedClasses.TimedOracleMachine

open Complexity Complexity.TM

/-- After each operation, the first bit of its result determines whether the loop stops. -/
abbrev timedIterLoop {k : ℕ} (M : TimedOracleMachine k) :=
  M.timedIterBody.repeatOnTape (vinIdx (k := k + 2))

/-- Prepared loop work tapes form a parked frame. -/
theorem timedIterEntry_parked {k : ℕ} (M : TimedOracleMachine k)
    (input fuel junk : Tape) (H : ℕ) (x : List Bool)
    (hf : Parked fuel) (hj : Parked junk) (hfSI : fuel.StartInvariant)
      (hjSI : junk.StartInvariant) :
    ∀ i, Parked ((M.timedIterEntry input fuel junk H x).work i) := by
  intro i
  let frame := bookTapes (k := k + 2) fuel junk H
  change Parked ((placeWorkCfg M.workCall.machine 3 0 frame (M.workCallEntry input x [])).work i)
  by_cases hm : placeWorkInMiddle 3 (k + 2 + 2) (post := 0) i
  · obtain ⟨j, rfl⟩ := (show ∃ j : Fin (k + 2 + 2), appIdx j = i from by
      refine ⟨placeWorkCoord 3 (k + 2 + 2) (post := 0) i hm, ?_⟩
      apply Fin.ext
      change 3 + (i.val - 3) = i.val
      exact Nat.add_sub_of_le hm.1)
    have he := placeWorkCfg_work_middle M.workCall.machine 3 0 frame (M.workCallEntry input x []) j
    unfold appIdx
    rw [he, workCallEntry_work]
    exact parked_init_input _
  · rw [placeWorkCfg_work_extra _ _ _ _ _ _ hm]
    exact ⟨bookTapes_head hf hj i hm, (bookTapes_startInvariant hfSI hjSI i hm).2⟩

/-- The accumulator is the binary word parked on the iteration's virtual input. -/
theorem timedIterEntry_inputWork {k : ℕ} (M : TimedOracleMachine k)
    (input fuel junk : Tape) (H : ℕ) (x : List Bool) :
    (M.timedIterEntry input fuel junk H x).work (vinIdx (k := k + 2)) =
      (Tape.init (x.map Γ.ofBool)).move Dir3.right := by
  let j := (Fin.last (k + 2)).castSucc
  let frame := bookTapes (k := k + 2) fuel junk H
  change (placeWorkCfg M.workCall.machine 3 0 frame (M.workCallEntry input x [])).work
    (appIdx j) = _
  have he := placeWorkCfg_work_middle M.workCall.machine 3 0 frame (M.workCallEntry input x []) j
  unfold appIdx
  rw [he, workCallEntry_work, ite_eq_left (show j.val = k + 2 from rfl)]

private theorem check_accumulator_head (x : List Bool) :
    ((Tape.init (x.map Γ.ofBool)).move Dir3.right).read = Γ.one ↔ x.head? = some true := by
  cases x with
  | nil => decide
  | cons b bs =>
    cases b <;> simp [Tape.read, Tape.move, Tape.init, Γ.ofBool]

/-- Iterating a real oracle machine follows the displayed sequence and halts at the
first true head bit. The time includes one loop transition and the scratch reset per step. -/
theorem timedIterLoop_run {k : ℕ} (M : TimedOracleMachine k) (oracle : Language)
    (input fuel junk : Tape) (H : ℕ) (hi : Parked input) (hiSI : input.StartInvariant)
    (hf : Parked fuel) (hfSI : fuel.StartInvariant) (hj : Parked junk) (hjSI : junk.StartInvariant)
    (Y : ℕ → List Bool) (length budget : ℕ)
    (hpositive : 0 < length)
    (hsteps : ∀ i < length, ∃ steps, M.PrintsAt oracle (Y i) [] (Y (i + 1)) steps ∧
      max (Y i).length 1 + steps + 2 ≤ H ∧ (Y (i + 1)).length + 1 ≤ H ∧
      steps + 3 + tailBound (k + 2) H (Y (i + 1)).length ≤ budget)
    (hstops : ∀ i, 0 < i → i ≤ length → ((Y i).head? = some true ↔ i = length)) :
    ∃ d t, t ≤ length * budget ∧
      M.timedIterLoop.ReachesIn oracle t
        (M.timedIterBody.repeatWrap (vinIdx (k := k + 2))
          (M.timedIterEntry input fuel junk H (Y 0))) d ∧
      M.timedIterLoop.machine.halted d ∧
      d.work = (M.timedIterEntry input fuel junk H (Y length)).work ∧ d.output = parkedBlank := by
  let body := M.timedIterBody
  let check := vinIdx (k := k + 2)
  let entry := fun i => M.timedIterEntry input fuel junk H (Y i)
  have go (remaining : ℕ) : ∀ i, i + remaining + 1 = length →
      ∃ d t, t ≤ (remaining + 1) * budget ∧
        M.timedIterLoop.ReachesIn oracle t (body.repeatWrap check (entry i)) d ∧
        M.timedIterLoop.machine.halted d ∧ d.work = (entry length).work ∧
          d.output = parkedBlank := by
    induction remaining with
    | zero =>
      intro i hlast
      have hil : i < length := by omega
      obtain ⟨s, hp, hH, hy, hb⟩ := hsteps i hil
      obtain ⟨d, u, hu, hrun, hh, hdi, hdo, hdw⟩ :=
        M.timedIterBody_run oracle input fuel junk H hi hiSI hf hfSI hj hjSI hp hH hy
      have hs : (d.work check).read = Γ.one := by
        rw [hdw, show (entry (i + 1)).work check =
          (Tape.init ((Y (i + 1)).map Γ.ofBool)).move Dir3.right from M.timedIterEntry_inputWork ..,
          check_accumulator_head]
        exact (hstops (i + 1) (by omega) (by omega)).2 (by omega)
      obtain ⟨f, hrun', hhalt, hfw, hfo⟩ := repeatOnTape_finish body check oracle hrun hh hs
      refine ⟨f, u + 1, by simp only [Nat.zero_add, Nat.one_mul]; omega, hrun', hhalt, ?_, ?_⟩
      · rw [hfw]
        funext j
        change transitionTape (d.work j) = (entry length).work j
        rw [hdw, show i + 1 = length by omega,
          transitionTape_eq_self (timedIterEntry_parked M input fuel junk H
            (Y length) hf hj hfSI hjSI j).read_ne_start]
      · rw [hfo]
        change transitionTape d.output = _
        rw [hdo, transitionTape_eq_self (t := parkedBlank) parked_parkedBlank.read_ne_start]
    | succ r ih =>
      intro i hlast
      have hil : i < length := by omega
      have hinext : i + 1 < length := by omega
      obtain ⟨s, hp, hH, hy, hb⟩ := hsteps i hil
      obtain ⟨d, u, hu, hrun, hh, hdi, hdo, hdw⟩ :=
        M.timedIterBody_run oracle input fuel junk H hi hiSI hf hfSI hj hjSI hp hH hy
      have hs : (d.work check).read ≠ Γ.one := by
        intro h
        rw [hdw, show (entry (i + 1)).work check =
          (Tape.init ((Y (i + 1)).map Γ.ofBool)).move Dir3.right
            from M.timedIterEntry_inputWork ..] at h
        exact (Nat.ne_of_lt hinext) ((hstops (i + 1) (by omega) hinext.le).1
          ((check_accumulator_head _).1 h))
      have hresume : body.repeatStart d = entry (i + 1) := by
        refine Cfg.ext rfl ?_ ?_ ?_
        · change transitionInput d.input = input
          rw [hdi, transitionInput_eq_self hi.read_ne_start]
        · funext j
          change transitionTape (d.work j) = (entry (i + 1)).work j
          rw [hdw, transitionTape_eq_self
            (timedIterEntry_parked M input fuel junk H (Y (i + 1)) hf hj hfSI hjSI j).read_ne_start]
        · change transitionTape d.output = parkedBlank
          rw [hdo, transitionTape_eq_self (t := parkedBlank) parked_parkedBlank.read_ne_start]
      have hnext := repeatOnTape_continue body check oracle hrun hh hs
      rw [hresume] at hnext
      obtain ⟨f, v, hv, htail, hhalt, hfw, hfo⟩ := ih (i + 1) (by omega)
      refine ⟨f, (u + 1) + v, ?_, M.timedIterLoop.reachesIn_trans oracle hnext htail,
        hhalt, hfw, hfo⟩
      have hsum := Nat.add_le_add (show u + 1 ≤ budget by omega) hv
      simpa only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, Nat.add_comm] using hsum
  simpa only [Nat.sub_add_cancel (Nat.succ_le_of_lt hpositive)] using go (length - 1) 0 (by omega)

end RelativizedClasses.TimedOracleMachine
