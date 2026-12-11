import SchubertSandwich.RelativizedClasses.TimedOracleIterSetup
import SchubertSandwich.RelativizedClasses.WorkToOutput

/-! # A uniform machine for bounded timed oracle iteration -/

namespace RelativizedClasses.TimedOracleMachine

open Complexity Complexity.TM

private abbrev printAccumulator {k : ℕ} (M : TimedOracleMachine k) :=
  ofPlain (copyWorkToOutputTM (vinIdx (k := k + 2))) M.timedIterBody.adviceTape

/-- Initialize, iterate the timed operation, then print the final accumulator. -/
abbrev timedIterate {k : ℕ} (M : TimedOracleMachine k) (p : Polynomial ℕ) :=
  ((M.timedIterSetup p).sequence M.timedIterLoop rfl).sequence (printAccumulator M) rfl

private theorem init_hasOutput (word : List Bool) :
    ((Tape.init (word.map Γ.ofBool)).move Dir3.right).HasOutput word := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have h : word[i]? = some (word[i]'hi) := List.getElem?_eq_getElem hi
    simp [Tape.move_cells, Tape.init, List.getElem?_map, h]
  · simp [Tape.move_cells, Tape.init, List.getElem?_map]

/-- The total runtime is the setup cost, a cost per iteration, and the final copy.
The same single oracle machine works for every input fitting these bounds. -/
theorem timedIterate_printsWithin {k : ℕ} (M : TimedOracleMachine k) (oracle : Language)
    (p : Polynomial ℕ) (x : List Bool) (Y : ℕ → List Bool) (length budget : ℕ)
    (h0 : Y 0 = pair [] x) (hp : x.length + 4 ≤ p.eval x.length) (hl : 0 < length)
    (hsteps : ∀ i < length, ∃ steps, M.PrintsAt oracle (Y i) [] (Y (i + 1)) steps ∧
      max (Y i).length 1 + steps + 2 ≤ p.eval x.length ∧
      (Y (i + 1)).length + 1 ≤ p.eval x.length ∧
      steps + 3 + tailBound (k + 2) (p.eval x.length) (Y (i + 1)).length ≤ budget)
    (hstops : ∀ i, 0 < i → i ≤ length → ((Y i).head? = some true ↔ i = length)) :
    (M.timedIterate p).PrintsWithin oracle x [] (Y length)
      (setupBound p x.length + tailBound (k + 2) (p.eval x.length) (pair [] x).length +
        length * budget + (Y length).length + 4) := by
  let H := p.eval x.length
  let setup := M.timedIterSetup p
  let loop := M.timedIterLoop
  let first := setup.sequence loop rfl
  let last := printAccumulator M
  let fuel := regTape x.length
  let junk := regTape H
  let check := vinIdx (k := k + 2)
  obtain ⟨a, t, ht, ha, hh, hi, hiSI, ho, hw⟩ := M.timedIterSetup_run oracle p x H rfl hp
  let entry := fun z => M.timedIterEntry a.input fuel junk H z
  have hswap : loop.sequenceStart setup a = M.timedIterBody.repeatWrap check (entry (Y 0)) := by
    refine Cfg.ext rfl (transitionInput_eq_self hi.read_ne_start) ?_ ?_
    · funext i
      change transitionTape (a.work i) = (entry (Y 0)).work i
      rw [hw, h0]
      exact transitionTape_eq_self
        (timedIterEntry_parked M a.input fuel junk H (pair [] x) (parked_regTape _)
          (parked_regTape _)
          (startInvariant_regTape _) (startInvariant_regTape _) i).read_ne_start
    · change transitionTape a.output = parkedBlank
      rw [ho]
      exact transitionTape_eq_self (t := parkedBlank) parked_parkedBlank.read_ne_start
  obtain ⟨b, u, hu, hb, hhalt, hbw, hbo⟩ :=
    M.timedIterLoop_run oracle a.input fuel junk H hi hiSI (parked_regTape _)
      (startInvariant_regTape _)
      (parked_regTape _) (startInvariant_regTape _) Y length budget hl hsteps hstops
  have hab := sequence_reachesIn setup loop rfl oracle ha hh (hswap.symm ▸ hb)
  let endFirst := phase2Wrap setup.machine loop.machine b
  let z := last.sequenceStart first endFirst
  have hz : z.work check = (Tape.init ((Y length).map Γ.ofBool)).move Dir3.right := by
    change transitionTape (b.work check) = _
    rw [hbw, M.timedIterEntry_inputWork]
    exact transitionTape_eq_self (parked_init_input _).read_ne_start
  have hzo : z.output = parkedBlank := by
    change transitionTape b.output = _
    rw [hbo]
    exact transitionTape_eq_self (t := parkedBlank) parked_parkedBlank.read_ne_start
  obtain ⟨c, v, hv, hc, hch, hco⟩ := copyWorkToOutputTM_hoareTime check
    (Y length) z.input z.work z.output
    ⟨by rw [hz]; rfl, hz.symm ▸ init_hasOutput _, hzo⟩
  have hc' : last.ReachesIn oracle v z c :=
    ofPlain_reachesIn (copyWorkToOutputTM check) M.timedIterBody.adviceTape oracle hc
  have hrun := sequence_reachesIn first last rfl oracle hab (congrArg Sum.inr hhalt) hc'
  dsimp only [H] at ht
  exact ⟨t + 1 + u + 1 + v, by omega, phase2Wrap first.machine last.machine c,
    hrun, congrArg Sum.inr hch, hco⟩

end RelativizedClasses.TimedOracleMachine
