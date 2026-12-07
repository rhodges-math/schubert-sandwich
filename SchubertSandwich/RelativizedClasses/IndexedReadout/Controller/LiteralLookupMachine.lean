import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.IndexedReadMachine
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RewindInputSpace
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.PairWorkRegisters
import Mathlib.Tactic.FinCases
import Complexitylib.Classes.P.Cobham.Internal.Iterate

/-! # A literal query whose real input tape returns to cell one -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Use a prepared work register as a binary address, read one bit, and rewind the real input. -/
def literalLookupTM : TM 2 := seqTM indexedReaderTM.retargetOutput rewindInputTM

/-- The input remains on the read-only tape. Tape zero carries just its binary address. -/
def literalLookupEntry (word address : List Bool) : MachineTapes 2 :=
  ⟨registerWord word, fun i => if i = 0 then registerWord address else parkedBlank,
    parkedBlank⟩

private theorem literalLookupEntry_cfg (word address : List Bool) :
    (literalLookupEntry word address).atState indexedReaderTM.retargetOutput.qstart =
      indexedReaderTM.retargetCfg (indexedReaderEntry word address 0) := by
  refine Cfg.ext ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · funext i
    fin_cases i <;> rfl
  · rfl

private theorem transitionTape_parked_of_invariant (tape : Tape)
    (invariant : tape.StartInvariant) : Parked (transitionTape tape) := by
  rw [transitionTape_of_startInvariant invariant]
  exact ⟨le_max_right _ _, invariant.2⟩

/-- The literal branch uses a binary-sized workspace even if it scans a long literal stream. -/
theorem literalLookup_run (word address : List Bool)
    (inside : Nat.fromBitsLE address < word.length) :
    ∃ last, WorkspaceBetween literalLookupTM (literalLookupEntry word address) last word.length
        (address.length + 2) ∧ last.input = registerWord word ∧ last.output = parkedBlank ∧
      (last.work 1).head = 1 ∧ (last.work 1).HasOutput [word[Nat.fromBitsLE address]] ∧
      ∀ i, (last.work i).StartInvariant ∧ Parked (last.work i) := by
  let reader := indexedReaderTM.retargetOutput
  let first := literalLookupEntry word address
  have left := indexedReader_outputOnWork word address 0 (by simpa)
  rw [← literalLookupEntry_cfg] at left
  obtain ⟨safe, stopped, reached, halt, answer, atOne, out⟩ := left
  obtain ⟨time, trace⟩ := reader.reaches_to_reachesIn reached
  have invariant : CfgStartInvariant (first.atState reader.qstart) := by
    refine ⟨registerWord_invariant word, fun i => ?_, startInvariant_initNil.move .right⟩
    fin_cases i
    · exact registerWord_invariant address
    · exact startInvariant_initNil.move .right
  have markers := reachesIn_startInvariant trace invariant.1 invariant.2.1 invariant.2.2
  let rewind := rewindInputTM (n := 2)
  let next : Cfg 2 rewind.Q :=
    ⟨rewind.qstart, transitionInput stopped.input, fun i => transitionTape (stopped.work i),
      transitionTape stopped.output⟩
  have nextInvariant : CfgStartInvariant next := by
    refine ⟨?_, fun i => ?_, ?_⟩
    · refine ⟨?_, fun i hi => ?_⟩
      · rw [show next.input.cells = stopped.input.cells from transitionInput_cells _]
        exact markers.1.1
      · rw [show next.input.cells = stopped.input.cells from transitionInput_cells _]
        exact markers.1.2 i hi
    · change (transitionTape (stopped.work i)).StartInvariant
      rw [transitionTape_of_startInvariant (markers.2.1 i)]
      exact markers.2.1 i
    · change (transitionTape stopped.output).StartInvariant
      rw [out, transitionTape_eq_self (t := parkedBlank) parked_parkedBlank.read_ne_start]
      exact startInvariant_initNil.move .right
  have nextParked : ∀ i, Parked (next.work i) :=
    fun i => transitionTape_parked_of_invariant _ (markers.2.1 i)
  have nextOutput : next.output = parkedBlank := by
    change transitionTape stopped.output = parkedBlank
    rw [out]
    exact transitionTape_eq_self (t := parkedBlank) parked_parkedBlank.read_ne_start
  have nextFits : next.WithinDecisionSpace word.length (address.length + 2) := by
    have h := safe stopped reached
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · change (transitionTape (stopped.work i)).head ≤ _
      rw [transitionTape_of_startInvariant (markers.2.1 i)]
      exact max_le (h.1.1 i) (by omega)
    · change (transitionInput stopped.input).head ≤ _
      by_cases atMarker : stopped.input.read = Γ.start
      · have atZero : stopped.input.head = 0 := by
          by_contra h
          exact markers.1.read_ne_start (by omega) atMarker
        simp [transitionInput, idleDir, atMarker, Tape.move, atZero]
      · rw [transitionInput_eq_self atMarker]
        exact h.1.2
    · rw [nextOutput]
      change 1 ≤ address.length + 2 + 1
      omega
  let P := fun (input : Tape) (work : Fin 2 → Tape) (output : Tape) =>
    input.cells = (registerWord word).cells ∧ work = next.work ∧ output = parkedBlank
  have rewindContract := rewindInputTM_hoareTime_frame (n := 2)
    (word.length + (address.length + 2) + 1) (P := P)
    (by rintro _ _ _ _ _ _ ⟨inputSame, workSame, outSame⟩ c _ w o
        exact ⟨c.trans inputSame, w.trans workSame, o.trans outSame⟩)
  have cellsSame : next.input.cells = (registerWord word).cells := by
    change (transitionInput stopped.input).cells = _
    rw [transitionInput_cells]
    exact input_cells_eq_of_reachesIn trace
  obtain ⟨finished, spent, _, ending, ended, inputHead, cells, work, output⟩ :=
    rewindContract next.input next.work next.output
      ⟨nextInvariant.1.1, nextInvariant.1.2, nextFits.1.2,
        nextOutput ▸ parked_parkedBlank.read_ne_start, nextOutput ▸ parked_parkedBlank.1,
        fun i => ⟨(nextParked i).read_ne_start, (nextParked i).1⟩, cellsSame, rfl, nextOutput⟩
  let last : MachineTapes 2 := ⟨finished.input, finished.work, finished.output⟩
  have result := seqTM_bounded_finish reader rewind (by omega) rfl invariant trace halt safe
    ending ended ((rewindInputTM_respectsWindow (by omega)).keepsWindow next
      rfl nextFits nextInvariant)
  have endpoint : finished = last.atState rewind.qhalt := Cfg.ext ended rfl rfl rfl
  have lastRun : WorkspaceBetween literalLookupTM first last word.length (address.length + 2) := by
    refine ⟨result.1, time + 1 + spent, ?_⟩
    have complete := result.2.1
    rw [endpoint] at complete
    exact complete
  refine ⟨last, lastRun, Tape.ext inputHead cells, output, ?_, ?_, fun i => ?_⟩
  · change (finished.work 1).head = 1
    rw [work]
    change (transitionTape (stopped.work 1)).head = _
    rw [transitionTape_of_startInvariant (markers.2.1 1), show (1 : Fin 2) = Fin.last 1 from rfl,
      atOne]
    rfl
  · change (finished.work 1).HasOutput _
    rw [work]
    change (transitionTape (stopped.work 1)).HasOutput _
    apply (Tape.hasOutput_congr (transitionTape_cells _ (markers.2.1 1).2) _).mpr
    rw [show (1 : Fin 2) = Fin.last 1 from rfl]
    simpa only [Nat.zero_add] using answer
  · change (finished.work i).StartInvariant ∧ Parked (finished.work i)
    rw [work]
    exact ⟨nextInvariant.2.1 i, nextParked i⟩

end RelativizedClasses
