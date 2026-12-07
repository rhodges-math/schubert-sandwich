import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.VirtualSymbolStep

/-! # Compact space bounds and terminal runs for the virtual machine -/

namespace RelativizedClasses

open Complexity CircuitIteration

/-- The immutable symbols of a virtual indexed tape can be fixed for a whole reachability proof. -/
theorem VirtualInputCfg.reaches_of_materialized {k : ℕ} (machine : TM k) (word : List Bool)
    {finish : Cfg k machine.Q} (run : machine.reaches (machine.initCfg word) finish) :
    let cells := (Tape.init (word.map Γ.ofBool)).cells
    ∃ virtual : VirtualInputCfg k machine.Q,
      virtual.toCfg cells = finish ∧ reaches machine cells (init machine) virtual := by
  dsimp only
  induction run with
  | refl => exact ⟨init machine, toCfg_init machine word, Relation.ReflTransGen.refl⟩
  | @tail before after run localStep ih =>
    obtain ⟨old, hold, holdRun⟩ := ih
    unfold TM.stepRel at localStep
    rw [← hold, ← step_eq] at localStep
    cases he : old.step machine ((Tape.init (word.map Γ.ofBool)).cells old.inputHead) with
    | none =>
      rw [he] at localStep
      cases localStep
    | some new =>
      have hnew : new.toCfg (Tape.init (word.map Γ.ofBool)).cells = after := by
        rw [he] at localStep
        exact Option.some.inj localStep
      exact ⟨new, hnew, holdRun.tail he⟩

/-- The hypothetical complete input is only used to prove the virtual terminal bit. -/
theorem VirtualInputCfg.reaches_indexed_of_decides {k length space : ℕ} (machine : TM k)
    (header : List Bool) (literal : Fin length → Bool) (bit : Bool)
    (h : DecidesBitWithin machine (header ++ List.ofFn literal) bit space) :
    ∃ finish, reaches machine (indexedLiteralCells header literal) (init machine) finish ∧
      finish.state = machine.qhalt ∧ finish.output.cells 1 = Γ.ofBool bit := by
  obtain ⟨last, trace, halted, value⟩ := h.2
  obtain ⟨virtual, hvirtual, htrace⟩ := reaches_of_materialized machine
    (header ++ List.ofFn literal) trace
  rw [← indexedLiteralCells_eq] at hvirtual htrace
  refine ⟨virtual, htrace, ?_, ?_⟩
  · change (virtual.toCfg (indexedLiteralCells header literal)).state = machine.qhalt
    rw [hvirtual]
    exact halted
  · change (virtual.toCfg (indexedLiteralCells header literal)).output.cells 1 = _
    rw [hvirtual]
    exact value

/-- Work tapes and output history fit a window controlled by space alone, with one cell for the
substitute symbol. The size of the materialized input is irrelevant to those tapes. -/
theorem VirtualInputCfg.withSymbol_fits {k space : ℕ} (machine : TM k) (word : List Bool)
    (bound : ∀ cfg, machine.reaches (machine.initCfg word) cfg →
      cfg.WithinDecisionSpace word.length space)
    (cfg : VirtualInputCfg k machine.Q)
    (reached : reaches machine (Tape.init (word.map Γ.ofBool)).cells (init machine) cfg)
    (symbol : Γ) : FitsTableauWindow (cfg.withSymbol symbol) (space + 3) := by
  let cells := (Tape.init (word.map Γ.ofBool)).cells
  have hrun : machine.reaches (machine.initCfg word) (cfg.toCfg cells) := by
    rw [← toCfg_init machine word]
    exact reaches_toCfg reached
  have h := bound _ hrun
  have hwork (i : Fin k) : (cfg.work i).head ≤ space := h.1.1 i
  have hout : cfg.output.head ≤ space + 1 := h.2
  obtain ⟨_, timed⟩ := machine.reaches_to_reachesIn hrun
  refine ⟨by change 1 < space + 3; omega, ?_, by change cfg.output.head < space + 3; omega, ?_⟩
  · intro i
    refine ⟨by change (cfg.work i).head < space + 3; have := hwork i; omega, ?_⟩
    intro address haddr
    exact machine.work_cells_far_of_reachesIn space timed
      (fun c hc j => (bound c hc).1.1 j)
      (fun _ pos far => by
        change (Tape.init []).cells pos = Γ.blank
        obtain ⟨index, rfl⟩ : ∃ index, pos = index + 1 := ⟨pos - 1, by omega⟩
        simp) i address (by omega)
  · have outside : ∀ c, machine.reaches (machine.initCfg word) c →
        ∀ address ≥ space + 3, c.output.cells address = Γ.blank := by
      intro c hc
      induction hc with
      | refl =>
        intro address had
        change (Tape.init []).cells address = Γ.blank
        obtain ⟨index, rfl⟩ : ∃ index, address = index + 1 := ⟨address - 1, by omega⟩
        simp
      | @tail before after hr step ih =>
        intro address had
        have oldHead := (bound before hr).2
        have hnext : windowAdvance machine before = after := by
          unfold windowAdvance
          rw [show machine.step before = some after from step]
          rfl
        let tap := outputTapeIndex k
        have hOut (c : Cfg k machine.Q) : finiteTapeOf c tap = c.output := by
          simp only [tap, outputTapeIndex, finiteTapeOf, dite_eq_right (by omega : ¬k + 1 < k),
            ite_eq_right (by omega : k + 1 ≠ k)]
        have hne : address ≠ (finiteTapeOf before tap).head := by
          rw [hOut]
          omega
        rw [← hnext, ← hOut (windowAdvance machine before), windowAdvance_tape,
          performWindowRule_cells, WindowRule.replacement, ite_eq_right (fun h => hne h.1),
          Option.getD_none, hOut]
        exact ih address had
    intro address haddr
    exact outside (cfg.toCfg cells) hrun address haddr

/-- The binary head coordinate and bounded writable tapes form a short machine frame. -/
theorem VirtualInputCfg.workerWord_length_le {k space : ℕ} (machine : TM k) (word : List Bool)
    (cfg : VirtualInputCfg k machine.Q) (fake : Tape)
    (charge : (cfg.toCfg (Tape.init (word.map Γ.ofBool)).cells).WithinDecisionSpace word.length
      space) :
    (pair cfg.inputHead.bits (windowStateBits machine (cfg.withInputTape fake) (space +
      3))).length ≤
      2 * (word.length + space + 1).size + 2 +
        windowStateWidth k (Fintype.card machine.Q) (space + 3) := by
  rw [pair_length, Nat.size_eq_bits_len, windowStateBits_length]
  have hb := inputHead_size_le charge
  omega

end RelativizedClasses
