import SchubertSandwich.RelativizedClasses.CircuitIteration.LoopMachine

/-! # One reusable work block for a timed subroutine orbit -/

namespace RelativizedClasses.CircuitIteration

open Complexity Complexity.TM

variable {k : ℕ}

/-- The controller runs a bounded-time subroutine on the packed word, restores scratch,
and reads the leading completion flag from the renewed packed word. -/
def wordLoop (body : TM k) : TM (3 + (k + 2) + 0) :=
  parkedLoopTM (iterBody body) vinIdx

/-- The parked work frame stores the current word and a reusable blank scratch block. -/
def wordWork (body : TM k) (word : ℕ → List Bool) (inp : Tape)
    (inputLength H : ℕ) (i : ℕ) : Fin (3 + (k + 2) + 0) → Tape :=
  iterFamily body word inp (regTape H) inputLength H i

private theorem wordWork_head (body : TM k) (word : ℕ → List Bool) (inp : Tape)
    (inputLength H i : ℕ) (j : Fin (3 + (k + 2) + 0)) :
    (wordWork body word inp inputLength H i j).head = 1 := by
  unfold wordWork
  rcases layout_cases j with rfl | rfl | rfl | ⟨a, rfl⟩
  · rw [iterFamily_rf]
    rfl
  · rw [iterFamily_wf]
    rfl
  · rw [iterFamily_junk]
    rfl
  · rw [iterFamily_app, applyPre_head]

/-- Each tape of the work frame starts off its left marker. -/
theorem parkedWordWork (body : TM k) (word : ℕ → List Bool) (inp : Tape)
    (inputLength H i : ℕ) (j : Fin (3 + (k + 2) + 0)) :
    Parked (wordWork body word inp inputLength H i j) := by
  unfold wordWork
  by_cases hj : j = rfIdx
  · rw [hj, iterFamily_rf]
    exact parked_regTape inputLength
  · exact iterFamily_parked (parked_regTape H) i j hj

private theorem wordWork_register (body : TM k) (word : ℕ → List Bool) (inp : Tape)
    (inputLength H i : ℕ) :
    wordWork body word inp inputLength H i vinIdx =
      (Tape.init ((word i).map Γ.ofBool)).move Dir3.right := by
  unfold wordWork vinIdx
  rw [iterFamily_app, applyPre_eq, ite_eq_left rfl]

/-- A canonical controller phase boundary, with the subroutine's scratch block reset. -/
def wordStart (body : TM k) (word : ℕ → List Bool) (inp : Tape)
    (inputLength H j : ℕ) : Cfg (3 + (k + 2) + 0) (wordLoop body).Q :=
  ⟨(wordLoop body).qstart, inp, wordWork body word inp inputLength H j, parkedBlank⟩

private theorem wordStep {G : List Bool → List Bool} {T : ℕ → ℕ} (body : TM k)
    (hG : body.ComputesInTime G T) (word : ℕ → List Bool) (inp : Tape)
    (hinp : Parked inp) (hinpSI : Tape.StartInvariant inp) (inputLength H j : ℕ)
    (hstep : word (j + 1) = G (word j))
    (hY : (word j).length ≤ H) (hT : 1 + T (word j).length ≤ H)
    (hnext : (word (j + 1)).length + 1 ≤ H) :
    let stop : Cfg (3 + (k + 2) + 0) (iterBody body).Q :=
      ⟨(iterBody body).qhalt, inp, wordWork body word inp inputLength H (j + 1), parkedBlank⟩
    ∃ t ≤ T (word j).length + 1 + tailBound k H (word (j + 1)).length,
      (wordLoop body).reachesIn t (wordStart body word inp inputLength H j)
        (wrapBody (iterBody body) vinIdx stop) := by
  rw [hstep] at hnext
  have ht := iterBody_hoareTime body hG H (word j) hY hT hnext inp hinp hinpSI
    (regTape inputLength) (regTape H) (parked_regTape _) (startInvariant_regTape _)
    (parked_regTape _) (startInvariant_regTape _)
  obtain ⟨d, t, htime, htrace, hhalt, hpost⟩ :=
    ht inp (wordWork body word inp inputLength H j) parkedBlank
      ⟨rfl, rfl, fun _ => iterFamily_app _ _, iterFamily_rf _, iterFamily_wf _,
        iterFamily_junk _⟩
  obtain ⟨hi, ho, hrf, hjunk, hwf, hAp⟩ := hpost
  have heq : d.work = wordWork body word inp inputLength H (j + 1) := by
    funext a
    unfold wordWork
    rcases layout_cases a with rfl | rfl | rfl | ⟨a, rfl⟩
    · rw [hrf, iterFamily_rf]
    · rw [hwf, iterFamily_wf]
    · rw [hjunk, iterFamily_junk]
    · rw [hAp, iterFamily_app, hstep]
  change d.state = (iterBody body).qhalt at hhalt
  have hd : d = ⟨(iterBody body).qhalt, inp,
      wordWork body word inp inputLength H (j + 1), parkedBlank⟩ := by
    cases d
    simp only [Cfg.mk.injEq]
    exact ⟨hhalt, hi, heq, ho⟩
  rw [hd] at htrace
  refine ⟨t, ?_, parkedLoop_body_run (iterBody body) vinIdx htrace⟩
  rwa [hstep]

/-- If each packed-state update is bounded in time and the packed orbit is bounded in length,
then the machine uses only one such time bound for its auxiliary space. The number of
rounds is absent from this space bound. -/
theorem wordLoop_verified {G : List Bool → List Bool} {T : ℕ → ℕ} (body : TM k)
    (hG : body.ComputesInTime G T) (word : ℕ → List Bool) (inp : Tape)
    (hinp : Parked inp) (hinpSI : Tape.StartInvariant inp)
    (inputLength H last budget startSpace : ℕ)
    (hstartSpace : 1 ≤ startSpace) (hinpLen : inp.head ≤ inputLength + startSpace + 1)
    (hnext : ∀ j ≤ last, word (j + 1) = G (word j))
    (hwidth : ∀ j ≤ last + 1, (word j).length + 1 ≤ H)
    (htime : ∀ j ≤ last, 1 + T (word j).length ≤ H)
    (hroundBudget : ∀ j ≤ last,
      T (word j).length + 1 + tailBound k H (word (j + 1)).length + 2 ≤ budget)
    (hcontinue : ∀ j < last, ∃ tail, word (j + 1) = false :: tail)
    (answer : Bool) (hfinished : word (last + 1) = finalWord answer) :
    let machine := wordLoop body
    let entry := wordStart body word inp inputLength H 0
    (∀ c, machine.reaches entry c → c.WithinDecisionSpace inputLength (startSpace + budget)) ∧
      ∃ c time, machine.reachesIn time entry c ∧ machine.halted c ∧
        c.output.cells 1 = Γ.ofBool answer := by
  let machine := wordLoop body
  let entry := wordStart body word inp inputLength H
  let stop (j : ℕ) : Cfg (3 + (k + 2) + 0) (iterBody body).Q :=
    ⟨(iterBody body).qhalt, inp, wordWork body word inp inputLength H (j + 1), parkedBlank⟩
  have hlocal (j : ℕ) (hj : j ≤ last) :
      ∃ t ≤ T (word j).length + 1 + tailBound k H (word (j + 1)).length,
        machine.reachesIn t (entry j) (wrapBody (iterBody body) vinIdx (stop j)) :=
    wordStep body hG word inp hinp hinpSI inputLength H j (hnext j hj)
      (by have := hwidth j (by omega); omega) (htime j hj) (hwidth (j + 1) (by omega))
  have hcontinueRun : ∀ j < last, ∃ t, 0 < t ∧ t ≤ budget ∧
      machine.reachesIn t (entry j) (entry (j + 1)) := by
    intro j hj
    obtain ⟨t, ht, hgo⟩ := hlocal j hj.le
    obtain ⟨tail, htail⟩ := hcontinue j hj
    have hzero : ((stop j).work vinIdx).read ≠ Γ.one := by
      change (wordWork body word inp inputLength H (j + 1) vinIdx).read ≠ _
      rw [wordWork_register, htail]
      intro hcontra
      exact (show Γ.zero ≠ Γ.one by decide) hcontra
    have hback : machine.step (wrapBody (iterBody body) vinIdx (stop j)) =
        some (entry (j + 1)) :=
      parkedLoop_restart (iterBody body) vinIdx rfl hinp
        (parkedWordWork body word inp inputLength H (j + 1)) parked_parkedBlank hzero
    exact ⟨t + 1, by omega, by have := hroundBudget j hj.le; omega,
      reachesIn_trans _ hgo (.step hback .zero)⟩
  have hfinishRun : ∃ c t, t ≤ budget ∧ machine.reachesIn t (entry last) c ∧
      machine.halted c ∧ c.output.cells 1 = Γ.ofBool answer := by
    obtain ⟨t, ht, hgo⟩ := hlocal last le_rfl
    have hbits : (stop last).work vinIdx = (Tape.init ([true, answer].map Γ.ofBool)).move
        Dir3.right := by
      change wordWork body word inp inputLength H (last + 1) vinIdx = _
      rw [wordWork_register, hfinished, finalWord]
    have hflag : ((stop last).work vinIdx).read = Γ.one := by
      rw [hbits]
      rfl
    have hanswer : ((stop last).work vinIdx).cells 2 = Γ.ofBool answer := by
      rw [hbits]
      rfl
    obtain ⟨c, hc, hhalt, hout⟩ := parkedLoop_finish (iterBody body) vinIdx rfl hinp
      (parkedWordWork body word inp inputLength H (last + 1)) parked_parkedBlank
      (wordWork_head body word inp inputLength H (last + 1) vinIdx) rfl hflag answer hanswer
    exact ⟨c, t + 2, by have := hroundBudget last le_rfl; omega,
      reachesIn_trans _ hgo hc, hhalt, hout⟩
  have hpark (j : ℕ) (_ : j ≤ last) : (entry j).WithinDecisionSpace inputLength startSpace :=
    ⟨⟨fun i => (wordWork_head body word inp inputLength H j i).le.trans hstartSpace, hinpLen⟩,
      by change 1 ≤ startSpace + 1; omega⟩
  have hlast : ∃ c t, t ≤ budget ∧ machine.reachesIn t (entry last) c ∧ machine.halted c := by
    obtain ⟨c, t, ht, htrace, hhalt, _⟩ := hfinishRun
    exact ⟨c, t, ht, htrace, hhalt⟩
  refine ⟨space_of_parked_rounds machine entry last budget inputLength startSpace hcontinueRun
    hlast hpark 0 (Nat.zero_le _), ?_⟩
  have runToLast : ∀ i ≤ last, ∃ t, machine.reachesIn t (entry 0) (entry i) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨0, .zero⟩
    | succ i ih =>
      intro hi
      obtain ⟨t, ht⟩ := ih (by omega)
      obtain ⟨s, _, _, hs⟩ := hcontinueRun i (by omega)
      exact ⟨t + s, reachesIn_trans _ ht hs⟩
  obtain ⟨t, ht⟩ := runToLast last le_rfl
  obtain ⟨c, s, _, hs, hhalt, hout⟩ := hfinishRun
  exact ⟨c, t + s, reachesIn_trans _ ht hs, hhalt, hout⟩

end RelativizedClasses.CircuitIteration
