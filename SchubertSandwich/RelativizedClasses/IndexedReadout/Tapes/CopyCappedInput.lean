import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RegisterDiscipline

/-! # Copy a prefix without loading an overlong read-only input -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Copy into a blank register until either the input or a unary quota is exhausted. -/
def copyCappedInputTM {n : ℕ} (dst quota : Fin n) : TM n where
  Q := CopyPhase
  qstart := .copying
  qhalt := .done
  δ := fun state input work output =>
    if state = .copying ∧ work quota = Γ.one ∧ (input = Γ.zero ∨ input = Γ.one) then
      (.copying, fun i => if i = dst then readBackWrite input else readBackWrite (work i),
        readBackWrite output, .right,
        fun i => if i = dst ∨ i = quota then .right else idleDir (work i), idleDir output)
    else allReadBack .done input work output
  δ_right_of_start := by
    intro state input work output
    dsimp only
    split
    · refine ⟨fun _ => rfl, ?_, idleDir_right_of_start⟩
      intro i hi
      change (if i = dst ∨ i = quota then Dir3.right else idleDir (work i)) = _
      split
      · rfl
      · exact idleDir_right_of_start hi
    · exact rightOfStart_allReadBack _ _ _

private def cappedInputNext {n : ℕ} (dst quota : Fin n) (bit : Bool) (c : Cfg n CopyPhase) :
    Cfg n CopyPhase :=
  ⟨.copying, c.input.move .right,
    fun i => if i = dst then (c.work i).writeAndMove (Γ.ofBool bit) .right
      else if i = quota then (c.work i).move .right else c.work i, c.output⟩

private theorem copyCappedInput_step {n : ℕ} (dst quota : Fin n) (bit : Bool)
    (c : Cfg n CopyPhase) (run : c.state = .copying) (source : c.input.read = Γ.ofBool bit)
    (allows : (c.work quota).read = Γ.one)
    (keep : ∀ i ≠ dst, i ≠ quota → Parked (c.work i)) (out : Parked c.output) :
    (copyCappedInputTM dst quota).step c = some (cappedInputNext dst quota bit c) := by
  have preserve (i : Fin n) (h₁ : i ≠ dst) (h₂ : i ≠ quota) :
      (c.work i).writeAndMove (readBackWrite (c.work i).read).toΓ
        (idleDir (c.work i).read) = c.work i :=
    transitionTape_eq_self (keep i h₁ h₂).read_ne_start
  have readQuota : (c.work quota).writeAndMove Γ.one .right = (c.work quota).move .right := by
    simpa only [allows, readBackWrite, Γw.toΓ] using
      writeAndMove_readBack (c.work quota) (by simp [allows]) .right
  have tail : c.output.writeAndMove (readBackWrite c.output.read).toΓ
      (idleDir c.output.read) = c.output :=
    transitionTape_eq_self out.read_ne_start
  cases bit <;>
    simp [TM.step, copyCappedInputTM, run, source, Γ.ofBool, allows, cappedInputNext]
  all_goals
    refine ⟨?_, tail⟩
    funext i
    by_cases hd : i = dst
    · simp [hd, readBackWrite]
    · by_cases hq : i = quota
      · subst i
        simpa [hd, allows, readBackWrite] using readQuota
      · rw [ite_eq_right hd, ite_eq_right (show ¬(i = dst ∨ i = quota) from fun h =>
          h.elim hd hq), ite_eq_right hd, ite_eq_right hq]
        exact preserve i hd hq

private theorem copyCappedInput_stop {n : ℕ} (dst quota : Fin n) (c : Cfg n CopyPhase)
    (run : c.state = .copying) (stop : c.input.read = Γ.blank ∨ (c.work quota).read = Γ.blank)
    (i : c.input.read ≠ Γ.start) (w : ∀ i, (c.work i).read ≠ Γ.start) (o : c.output.read ≠
      Γ.start) :
    (copyCappedInputTM dst quota).step c = some ⟨.done, c.input, c.work, c.output⟩ := by
  have falls : ¬((c.work quota).read = Γ.one ∧ (c.input.read = Γ.zero ∨ c.input.read = Γ.one)) := by
    rcases stop with stop | stop <;> simp [stop]
  have hInput : c.input.move (idleDir c.input.read) = c.input := by
    simp [idleDir, i, Tape.move]
  have hWork : (fun i => (c.work i).writeAndMove (readBackWrite (c.work i).read).toΓ
      (idleDir (c.work i).read)) = c.work := funext fun i => transitionTape_eq_self (w i)
  have hOut := transitionTape_eq_self o
  simp [TM.step, copyCappedInputTM, run, falls, allReadBack, hInput]
  exact ⟨hWork, hOut⟩

private def readRegisterAt (word : List Bool) (j : ℕ) : Tape :=
  ⟨j + 1, (registerWord word).cells⟩

private theorem readRegisterAt_read_lt (word : List Bool) (j : ℕ) (h : j < word.length) :
    (readRegisterAt word j).read = Γ.ofBool word[j] :=
  Tape.init_ofBool_cells_lt word j h

private theorem readRegisterAt_read_ge (word : List Bool) (j : ℕ) (h : word.length ≤ j) :
    (readRegisterAt word j).read = Γ.blank :=
  Tape.init_ofBool_cells_ge word j h

private theorem readRegisterAt_not_marker (word : List Bool) (j : ℕ) :
    (readRegisterAt word j).read ≠ Γ.start := by
  by_cases h : j < word.length
  · rw [readRegisterAt_read_lt word j h]
    cases word[j] <;> decide
  · rw [readRegisterAt_read_ge word j (Nat.le_of_not_gt h)]
    decide

private theorem readRegisterAt_writeBit (word : List Bool) (j : ℕ) (h : j < word.length) :
    (readRegisterAt (word.take j) j).writeAndMove (Γ.ofBool word[j]) .right =
      readRegisterAt (word.take (j + 1)) (j + 1) := by
  let tape := readRegisterAt (word.take j) j
  have trace : tape.HasBinaryPrefix (word.take j) := by
    refine ⟨?_, (registerWord_output _).1, fun i hi => Tape.init_ofBool_cells_ge _ _ hi⟩
    simp only [tape, readRegisterAt, List.length_take, Nat.min_eq_left h.le]
  have next := Tape.hasBinaryPrefix_write_bit word[j] trace
  rw [List.take_concat_get' word j h] at next
  refine Tape.ext ?_ (next.cells_eq_init ?_)
  · simpa only [tape, readRegisterAt, List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt h),
      Nat.succ_eq_add_one] using next.1
  · have mark : tape.StartInvariant := registerWord_invariant _
    rw [← Γw.ofBool_toΓ]
    exact (mark.writeAndMove _ _).1

private def cappedCopySnapshot {n : ℕ} (dst quota : Fin n) (raw : List Bool) (cap j : ℕ)
    (other : Fin n → Tape) (out : Tape) (state : CopyPhase) : Cfg n CopyPhase :=
  ⟨state, readRegisterAt raw j, fun i =>
    if i = dst then readRegisterAt (raw.take j) j
    else if i = quota then readRegisterAt (List.replicate cap true) j
    else other i, out⟩

/-- After the capped copy, the input and moving work heads stop after the copied prefix. -/
def MachineTapes.cappedCopyExit {n : ℕ} (tapes : MachineTapes n)
    (dst quota : Fin n) (raw : List Bool) (cap : ℕ) : MachineTapes n :=
  let j := min raw.length cap
  ⟨readRegisterAt raw j, fun i => if i = dst then readRegisterAt (raw.take j) j
    else if i = quota then readRegisterAt (List.replicate cap true) j else tapes.work i,
      tapes.output⟩

private theorem cappedCopySnapshot_step {n : ℕ} (dst quota : Fin n) (unique : dst ≠ quota)
    (raw : List Bool) (cap j : ℕ) (other : Fin n → Tape) (out : Tape)
    (hj : j < min raw.length cap)
    (parked : ∀ i ≠ dst, i ≠ quota → Parked (other i)) (hout : Parked out) :
    let before := cappedCopySnapshot dst quota raw cap j other out .copying
    let after := cappedCopySnapshot dst quota raw cap (j + 1) other out .copying
    (copyCappedInputTM dst quota).step before = some after := by
  intro before after
  have rawFit := hj.trans_le (min_le_left _ _)
  have capFit : j < (List.replicate cap true).length := by
    simpa only [List.length_replicate] using hj.trans_le (min_le_right _ _)
  have capRead : (before.work quota).read = Γ.one := by
    simp only [before, cappedCopySnapshot, ite_eq_right unique.symm, ite_true]
    rw [readRegisterAt_read_lt _ j capFit]
    simp only [List.getElem_replicate, Γ.ofBool]
  have step := copyCappedInput_step dst quota raw[j] before rfl
    (readRegisterAt_read_lt raw j rawFit) capRead (fun i hd hq => by
      simpa only [before, cappedCopySnapshot, ite_eq_right hd, ite_eq_right hq] using parked i hd
        hq)
    hout
  rw [step]
  apply congrArg some
  refine Cfg.ext rfl rfl ?_ rfl
  funext i
  by_cases hd : i = dst
  · simpa only [before, after, cappedCopySnapshot, cappedInputNext, ite_eq_left hd] using
      readRegisterAt_writeBit raw j rawFit
  · by_cases hq : i = quota
    · simp only [before, after, cappedCopySnapshot, cappedInputNext, ite_eq_right hd, ite_eq_left
        hq]
      rfl
    · simp only [before, after, cappedCopySnapshot, cappedInputNext, ite_eq_right hd, ite_eq_right
        hq]

/-- The complete read-only pass stops exactly at the lesser of the input length and the cap. -/
theorem copyCappedInput_run {n : ℕ} (dst quota : Fin n) (unique : dst ≠ quota) (raw : List Bool)
    (cap : ℕ) (work : Fin n → Tape) (out : Tape) (blank : work dst = parkedBlank)
    (amount : work quota = registerWord (List.replicate cap true))
    (parked : ∀ i ≠ dst, i ≠ quota → Parked (work i)) (hout : Parked out) :
    let j := min raw.length cap
    let start : Cfg n CopyPhase := ⟨.copying, registerWord raw, work, out⟩
    let finish : Cfg n CopyPhase := cappedCopySnapshot dst quota raw cap j work out .done
    (copyCappedInputTM dst quota).reachesIn (j + 1) start finish := by
  intro j start finish
  let snap := fun i => cappedCopySnapshot dst quota raw cap i work out .copying
  have init : start = snap 0 := by
    refine Cfg.ext rfl rfl ?_ rfl
    funext i
    by_cases hd : i = dst
    · subst i
      simp only [start, snap, cappedCopySnapshot, ite_true, List.take_zero]
      exact blank
    · by_cases hq : i = quota
      · subst i
        simp only [start, snap, cappedCopySnapshot, ite_eq_right hd, ite_true]
        exact amount
      · simp only [start, snap, cappedCopySnapshot, ite_eq_right hd, ite_eq_right hq]
  have visit (i : ℕ) (hi : i ≤ j) :
      (copyCappedInputTM dst quota).reachesIn i start (snap i) := by
    induction i with
    | zero => exact init.symm ▸ .zero
    | succ i ih =>
      exact reachesIn_trans _ (ih (by omega)) (.step
        (cappedCopySnapshot_step dst quota unique raw cap i work out (by omega) parked hout) .zero)
  have endRead : (snap j).input.read = Γ.blank ∨ ((snap j).work quota).read = Γ.blank := by
    rcases le_total raw.length cap with hs | hs
    · left
      exact readRegisterAt_read_ge _ _ (by simp [j, min_eq_left hs])
    · right
      change ((if quota = dst then _ else if quota = quota then _ else _ : Tape)).read = _
      rw [ite_eq_right unique.symm, ite_eq_left rfl]
      exact readRegisterAt_read_ge _ _ (by simp [j, min_eq_right hs])
  have noWorkMarker (i : Fin n) : ((snap j).work i).read ≠ Γ.start := by
    change (if i = dst then _ else if i = quota then _ else _ : Tape).read ≠ _
    split_ifs with hd hq
    · exact readRegisterAt_not_marker _ _
    · exact readRegisterAt_not_marker _ _
    · exact (parked i hd hq).read_ne_start
  have stop := copyCappedInput_stop dst quota (snap j) rfl endRead
    (readRegisterAt_not_marker _ _) noWorkMarker hout.read_ne_start
  exact reachesIn_trans _ (visit j le_rfl) (.step stop .zero)

/-- A bounded copy leaves exact contents on the input, copied-word, and quota tapes. -/
theorem copyCappedInput_between {n : ℕ} (dst quota : Fin n) (unique : dst ≠ quota)
    (tapes : MachineTapes n) (raw : List Bool) (cap space : ℕ)
    (input : tapes.input = registerWord raw) (blank : tapes.work dst = parkedBlank)
    (amount : tapes.work quota = registerWord (List.replicate cap true)) (parked : tapes.Parked)
    (fits : (tapes.atState (copyCappedInputTM dst quota).qstart).WithinDecisionSpace raw.length
      space) :
    WorkspaceBetween (copyCappedInputTM dst quota) tapes (tapes.cappedCopyExit dst quota raw cap)
      raw.length (space + (cap + 1)) := by
  have timed := copyCappedInput_run dst quota unique raw cap tapes.work tapes.output blank amount
    (fun i _ _ => parked.2.1 i) parked.2.2
  have begin : tapes.atState (copyCappedInputTM dst quota).qstart =
      ⟨.copying, registerWord raw, tapes.work, tapes.output⟩ :=
    Cfg.ext rfl input rfl rfl
  have run : (copyCappedInputTM dst quota).reachesIn (min raw.length cap + 1)
      (tapes.atState (copyCappedInputTM dst quota).qstart)
      ((tapes.cappedCopyExit dst quota raw cap).atState (copyCappedInputTM dst quota).qhalt) :=
    begin.symm ▸ timed
  exact (WorkspaceBetween.of_timed fits run).mono (Nat.add_le_add_left
    (Nat.add_le_add_right (min_le_right _ _) 1) _)

/-- Both scan counters move within the advertised work window, with other registers preserved. -/
theorem MachineTapes.cappedCopyExit_spec {n : ℕ} (tapes : MachineTapes n)
    (dst quota : Fin n) (raw : List Bool) (cap : ℕ)
    (parked : tapes.Parked) (markers : tapes.Markers) :
    let last := tapes.cappedCopyExit dst quota raw cap
    last.Parked ∧ last.Markers ∧ last.input.cells = (registerWord raw).cells ∧
    (last.work dst).cells = (registerWord (raw.take (cap))).cells ∧
    ∀ i, i ≠ dst → i ≠ quota → last.work i = tapes.work i := by
  intro last
  have take : raw.take (min raw.length cap) = raw.take cap := by
    by_cases h : raw.length ≤ cap
    · simp only [min_eq_left h, List.take_length, List.take_of_length_le h]
    · rw [min_eq_right (le_of_not_ge h)]
  have keeps : ∀ i, i ≠ dst → i ≠ quota → last.work i = tapes.work i := by
    intro i h₁ h₂
    simp only [last, cappedCopyExit, ite_eq_right h₁, ite_eq_right h₂]
  have marker (word : List Bool) (i : ℕ) : (readRegisterAt word i).StartInvariant :=
    registerWord_invariant word
  have park (word : List Bool) (i : ℕ) : TM.Parked (readRegisterAt word i) :=
    ⟨Nat.succ_pos _, (marker word i).2⟩
  refine ⟨⟨park _ _, ?_, parked.2.2⟩, ⟨marker _ _, ?_, markers.2.2⟩, rfl, ?_, keeps⟩
  · intro i
    change TM.Parked (if i = dst then _ else if i = quota then _ else _)
    split_ifs with h₁ h₂
    · exact park _ _
    · exact park _ _
    · exact parked.2.1 i
  · intro i
    change (if i = dst then _ else if i = quota then _ else _ : Tape).StartInvariant
    split_ifs with h₁ h₂
    · exact marker _ _
    · exact marker _ _
    · exact markers.2.1 i
  · simp only [last, cappedCopyExit, ite_true, take, readRegisterAt]

end RelativizedClasses
