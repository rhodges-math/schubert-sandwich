import SchubertSandwich.RelativizedClasses.CircuitIteration.LoopExecution

/-! # Initializing a packed-word loop from a fresh input tape -/

namespace RelativizedClasses.CircuitIteration

open Complexity Complexity.TM

variable {k : ℕ}

/-- Read the input into the standard iteration word and allocate one reusable scratch block. -/
def wordPrepare (k : ℕ) (padding : Polynomial ℕ) : TM (3 + (k + 2) + 0) :=
  seqTM (iterSetup k padding) (iterTail k)

/-- Run the bounded-workspace controller starting from a fresh input configuration. -/
def wordDriver (body : TM k) (padding : Polynomial ℕ) : TM (3 + (k + 2) + 0) :=
  seqTM (wordPrepare k padding) (wordLoop body)

/-- Initialization time depends on the input length and the polynomial scratch padding only. -/
def wordPrepareBudget (k : ℕ) (p : Polynomial ℕ) (n : ℕ) : ℕ :=
  setupBound p n + 1 + tailBound k (p.eval n) (n + 2)

/-- Initialization has a polynomial time bound and leaves all work heads parked. -/
theorem wordPrepareBudget_poly (k : ℕ) (p : Polynomial ℕ) :
    PolyBound (wordPrepareBudget k p) :=
  (polyBound_setupBound p).add ((PolyBound.const 1).add
    (polyBound_tailBound k p _ (PolyBound.id.add (PolyBound.const 2)))) |>.mono
      (fun n => by dsimp only [wordPrepareBudget]; omega)

/-- Initialization produces the parked scratch frame, with a seed containing the input word. -/
theorem wordPrepare_verified (body : TM k) (p : Polynomial ℕ) (x : List Bool)
    (Y : ℕ → List Bool) (hseed : Y 0 = pair [] x)
    (hpad : x.length + 4 ≤ p.eval x.length) :
    ∃ c t, t ≤ wordPrepareBudget k p x.length ∧
      (wordPrepare k p).reachesIn t ((wordPrepare k p).initCfg x) c ∧
      (wordPrepare k p).halted c ∧
      Parked c.input ∧ Tape.StartInvariant c.input ∧
      c.work = wordWork body Y c.input x.length (p.eval x.length) 0 ∧
      c.output = parkedBlank := by
  let H := p.eval x.length
  have hs := iterSetup_hoareTime (k := k) p x H rfl hpad
  obtain ⟨s, t, htime, htrace, hhalt, hpost⟩ :=
    hs (Tape.init (x.map Γ.ofBool)) (fun _ => Tape.init []) (Tape.init []) ⟨rfl, rfl, rfl⟩
  obtain ⟨hsi, hblank, hres, hbound, hrf, hwf, hjunk⟩ := hpost
  let moved := transitionInput s.input
  have hmoved : moved = (⟨max s.input.head 1, s.input.cells⟩ : Tape) :=
    move_idleDir_eq_of_startInvariant hsi
  have hP : Parked moved := by
    rw [hmoved]
    exact ⟨le_max_right _ _, hsi.2⟩
  have hSI : Tape.StartInvariant moved := by
    rw [hmoved]
    exact hsi
  have hy : (Y 0).length + 1 ≤ H := by
    simp only [hseed, pair_length, List.length_nil, Nat.mul_zero, Nat.zero_add]
    omega
  have htail := iterTail_hoareTime body H (Y 0) hy moved hP hSI
    (regTape x.length) (regTape H) (parked_regTape _) (startInvariant_regTape _)
    (parked_regTape _) (startInvariant_regTape _)
  have hsres : (transitionTape (s.work resIdx)).HasOutput (Y 0) := by
    change (transitionTape (s.work (appIdx (Fin.last (k + 1))))).HasOutput (Y 0)
    rw [hseed]
    exact (Tape.hasOutput_congr
        (transitionTape_cells _ (hbound (Fin.last (k + 1))).1.2).symm _).mp hres
  have hswork (j : Fin (k + 2)) :
      Tape.StartInvariant (transitionTape (s.work (appIdx j))) ∧
        (transitionTape (s.work (appIdx j))).head ≤ H ∧
        ∀ c, H < c → (transitionTape (s.work (appIdx j))).cells c = Γ.blank := by
    obtain ⟨hsj, hj, hb⟩ := hbound j
    have hcells := transitionTape_cells (s.work (appIdx j)) hsj.2
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨by rw [hcells]; exact hsj.1, fun c hc => by rw [hcells]; exact hsj.2 c hc⟩
    · rw [transitionTape_of_startInvariant hsj]
      change max (s.work (appIdx j)).head 1 ≤ H
      exact max_le hj (by omega)
    · intro c hc
      rw [hcells]
      exact hb c hc
  obtain ⟨d, u, hu, htraceTail, hhaltTail, hpostTail⟩ :=
    htail moved (fun i => transitionTape (s.work i)) (transitionTape s.output)
      ⟨rfl, by rw [hblank]; exact parked_parkedBlank.transitionTape_eq_self, hsres, hswork,
        by
          change transitionTape (s.work rfIdx) = _
          rw [hrf]
          exact (parked_regTape _).transitionTape_eq_self,
        by
          change transitionTape (s.work wfIdx) = _
          rw [hwf]
          exact (parked_regTape _).transitionTape_eq_self,
        by
          change transitionTape (s.work junkIdx) = _
          rw [hjunk]
          exact (parked_regTape _).transitionTape_eq_self⟩
  obtain ⟨hin, hout, hfuel, hjunk', hpad', hblock⟩ := hpostTail
  have hw : d.work = wordWork body Y d.input x.length H 0 := by
    rw [hin]
    funext i
    unfold wordWork
    rcases layout_cases i with rfl | rfl | rfl | ⟨j, rfl⟩
    · rw [hfuel, iterFamily_rf]
    · rw [hpad', iterFamily_wf]
    · rw [hjunk', iterFamily_junk]
    · rw [hblock, iterFamily_app]
  let wrapped := phase2Wrap (iterSetup k p) (iterTail k) d
  refine ⟨wrapped, t + 1 + u, ?_, ?_, ?_, ?_, ?_, hw, hout⟩
  · have hlen : (Y 0).length = x.length + 2 := by simp [hseed, pair_length]; omega
    rw [hlen] at hu
    dsimp only [H] at hu
    unfold wordPrepareBudget
    omega
  · exact seqTM_reachesIn_of_reachesIn _ _ htrace hhalt htraceTail
  · exact (phase2Wrap_halted_iff _ _ _).mpr hhaltTail
  · exact hin ▸ hP
  · exact hin ▸ hSI

/-- A packed-word proof can be run directly from the input word. Initialization time and one
iteration's time bound suffice to bound all reachable configurations of the decision machine. -/
theorem wordDriver_verified {G : List Bool → List Bool} {T : ℕ → ℕ} (body : TM k)
    (hG : body.ComputesInTime G T) (p : Polynomial ℕ) (x : List Bool) (Y : ℕ → List Bool)
    (last budget : ℕ) (hseed : Y 0 = pair [] x) (hpad : x.length + 4 ≤ p.eval x.length)
    (hnext : ∀ j ≤ last, Y (j + 1) = G (Y j))
    (hwidth : ∀ j ≤ last + 1, (Y j).length + 1 ≤ p.eval x.length)
    (htime : ∀ j ≤ last, 1 + T (Y j).length ≤ p.eval x.length)
    (hroundBudget : ∀ j ≤ last,
      T (Y j).length + 1 + tailBound k (p.eval x.length) (Y (j + 1)).length + 2 ≤ budget)
    (hcontinue : ∀ j < last, ∃ tail, Y (j + 1) = false :: tail)
    (answer : Bool) (hfinished : Y (last + 1) = finalWord answer) :
    DecidesBitWithin (wordDriver body p) x answer
      (wordPrepareBudget k p x.length + 1 + budget) := by
  let prep := wordPrepare k p
  let machine := wordLoop body
  let B := wordPrepareBudget k p x.length
  obtain ⟨c, t, ht, hinit, hhalt, hp, hsi, hwork, hout⟩ :=
    wordPrepare_verified body p x Y hseed hpad
  have hinpHead : c.input.head ≤ x.length + (B + 1) + 1 := by
    have hh := (head_le_start_add_of_reachesIn prep hinit).1
    change c.input.head ≤ 0 + t at hh
    omega
  let next := wordStart body Y c.input x.length (p.eval x.length) 0
  have hnextEq : next = ⟨machine.qstart, transitionInput c.input,
      fun i => transitionTape (c.work i), transitionTape c.output⟩ := by
    refine Cfg.ext rfl ?_ ?_ ?_
    · exact hp.transitionInput_eq_self.symm
    · rw [show next.work = wordWork body Y c.input x.length (p.eval x.length) 0 from rfl, ← hwork]
      funext i
      have hpw : Parked (c.work i) := by
        rw [hwork]
        exact parkedWordWork body Y c.input x.length (p.eval x.length) 0 i
      exact hpw.transitionTape_eq_self.symm
    · change parkedBlank = transitionTape c.output
      rw [hout]
      exact parked_parkedBlank.transitionTape_eq_self.symm
  obtain ⟨hloopSpace, d, u, hloopTrace, hloopHalt, hanswer⟩ :=
    wordLoop_verified body hG Y c.input hp hsi x.length (p.eval x.length) last budget
      (B + 1) (by omega) hinpHead hnext hwidth htime hroundBudget hcontinue answer hfinished
  constructor
  · have pwin : prep.KeepsWindowOn (fun q => q = prep.initCfg x) x.length B := by
      have hs := keepsWindowOn_of_haltsIn
        (tm := prep) (pre := fun q => q = prep.initCfg x) (inputLength := x.length)
        (h := 0) (t := B)
        (fun q h i => by rw [h]; rfl)
        (fun q h => by rw [h]; change 0 ≤ x.length + 0 + 1; omega)
        (fun q h => by rw [h]; change 0 ≤ 1; decide)
        (fun q h => ⟨c, t, ht, h ▸ hinit, hhalt⟩)
      simpa only [Nat.zero_add] using hs
    have kw := seqTM_keepsWindowOn prep machine
      (inputLength := x.length) (space := B + 1 + budget) (by omega)
      (pre₁ := fun q => q = prep.initCfg x) (pre₂ := fun q => q = next)
      (mid := fun inp work out => inp = c.input ∧ work = c.work ∧ out = c.output)
      (fun q h =>
        h ▸ ⟨rfl, initCfg_withinDecisionSpace prep x _ _, cfgStartInvariant_initCfg prep x⟩)
      (pwin.mono_space (by omega))
      (fun q h => ⟨c, h ▸ reaches_of_reachesIn hinit, hhalt, ⟨rfl, rfl, rfl⟩⟩)
      (fun q h e he => by
        change q = next at h
        subst q
        exact hloopSpace e he)
      (fun inp work out h => by obtain ⟨rfl, rfl, rfl⟩ := h; exact hnextEq.symm)
    intro e he
    exact kw _ ⟨prep.initCfg x, rfl, rfl⟩ e he
  · have htLoop : machine.reachesIn u
        ⟨machine.qstart, transitionInput c.input, fun i => transitionTape (c.work i),
          transitionTape c.output⟩ d := by
      rw [← hnextEq]
      exact hloopTrace
    refine ⟨phase2Wrap prep machine d, reaches_of_reachesIn
      (seqTM_reachesIn_of_reachesIn prep machine hinit hhalt htLoop), ?_, hanswer⟩
    exact (phase2Wrap_halted_iff prep machine d).mpr hloopHalt

end RelativizedClasses.CircuitIteration
