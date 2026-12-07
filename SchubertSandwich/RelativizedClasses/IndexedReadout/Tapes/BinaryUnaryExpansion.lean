import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.IndexedReadMachine
import Complexitylib.Models.TuringMachine.Tape.Encoding

/-! # Expanding a binary counter into bounded unary scratch -/

namespace RelativizedClasses

open Complexity Complexity.TM

private def unaryWriteTape (amount : ℕ) : Tape :=
  { Tape.init ((List.replicate amount true).map Γ.ofBool) with head := amount + 1 }

private theorem unaryWriteTape_prefix (amount : ℕ) :
    (unaryWriteTape amount).HasBinaryPrefix (List.replicate amount true) := by
  refine ⟨by simp [unaryWriteTape], fun i h => ?_, fun i h => ?_⟩
  · exact Tape.init_ofBool_cells_lt _ i h
  · exact Tape.init_ofBool_cells_ge _ i h

private theorem unaryWriteTape_succ (amount : ℕ) :
    (unaryWriteTape amount).writeAndMove Γ.one .right = unaryWriteTape (amount + 1) := by
  have written := Tape.hasBinaryPrefix_write_bit true (unaryWriteTape_prefix amount)
  rw [← List.replicate_succ'] at written
  have expected := unaryWriteTape_prefix (amount + 1)
  apply Tape.ext (written.1.trans expected.1.symm)
  funext i
  cases i with
  | zero =>
    simp [Tape.writeAndMove, Tape.write, Tape.move_cells, unaryWriteTape, Tape.init]
  | succ i =>
    by_cases inside : i < (List.replicate (amount + 1) true).length
    · exact (written.2.1 i inside).trans (expected.2.1 i inside).symm
    · exact (written.2.2 i (Nat.le_of_not_gt inside)).trans
        (expected.2.2 i (Nat.le_of_not_gt inside)).symm

private theorem unaryWriteTape_idle (amount : ℕ) :
    (unaryWriteTape amount).writeAndMove
      (readBackWrite (unaryWriteTape amount).read).toΓ
      (idleDir (unaryWriteTape amount).read) = unaryWriteTape amount := by
  have nonmarker : (unaryWriteTape amount).read ≠ Γ.start := by
    rw [(unaryWriteTape_prefix amount).read_blank]
    decide
  exact Tape.writeAndMove_readBack_idle_of_ne_start _ nonmarker

/-- Use the same binary countdown, emitting a unary mark for each successful decrement. -/
def unaryExpansionTM : TM 1 where
  Q := indexedReaderTM.Q
  qstart := indexedReaderTM.qstart
  qhalt := indexedReaderTM.qhalt
  δ state input work output :=
    let next := indexedReaderTM.δ state Γ.one work Γ.blank
    let emit := next.2.2.2.1 = .right
    (next.1, next.2.1, if emit then Γw.one else readBackWrite output, idleDir input,
      next.2.2.2.2.1, if emit then Dir3.right else idleDir output)
  δ_right_of_start := by
    intro state input work output
    refine ⟨fun h => by simp [h, idleDir], ?_, fun h => by simp [h, idleDir]⟩
    exact (indexedReaderTM.δ_right_of_start state Γ.one work Γ.blank).2.1

private def unaryExpansionCfg (input : Tape) (source : Cfg 1 indexedReaderTM.Q) :
    Cfg 1 unaryExpansionTM.Q :=
  ⟨source.state, input, source.work, unaryWriteTape (source.input.head - 1)⟩

private theorem unaryExpansion_step (input : Tape) (parked : Parked input)
    {source target : Cfg 1 indexedReaderTM.Q}
    (step : indexedReaderTM.step source = some target)
    (positive : 1 ≤ source.input.head) (nonmarker : source.input.read ≠ Γ.start) :
    unaryExpansionTM.step (unaryExpansionCfg input source) =
      some (unaryExpansionCfg input target) := by
  let next := indexedReaderTM.δ source.state Γ.one (fun i => (source.work i).read) Γ.blank
  obtain ⟨inputNext, direction, stateNext, workNext⟩ := indexedReader_input_step step nonmarker
  change target.input = source.input.move next.2.2.2.1 at inputNext
  change next.2.2.2.1 = .stay ∨ next.2.2.2.1 = .right at direction
  change target.state = next.1 at stateNext
  change target.work = fun i =>
    (source.work i).writeAndMove (next.2.1 i).toΓ (next.2.2.2.2.1 i) at workNext
  have active : source.state ≠ indexedReaderTM.qhalt := TM.state_ne_qhalt_of_step step
  have idleInput : input.move (idleDir input.read) = input := by
    rw [idleDir, ite_eq_right parked.read_ne_start]
    rfl
  unfold TM.step
  change (if source.state = indexedReaderTM.qhalt then none else _) = _
  rw [ite_eq_right active]
  apply congrArg some
  apply Cfg.ext stateNext.symm idleInput workNext.symm
  rcases direction with stay | advance
  · have same : target.input.head = source.input.head := by
      rw [inputNext, stay]
      rfl
    change (unaryWriteTape (source.input.head - 1)).writeAndMove
      (if next.2.2.2.1 = .right then Γw.one else
        readBackWrite (unaryWriteTape (source.input.head - 1)).read).toΓ
      (if next.2.2.2.1 = .right then .right else
        idleDir (unaryWriteTape (source.input.head - 1)).read) =
        unaryWriteTape (target.input.head - 1)
    simpa [stay, same] using unaryWriteTape_idle (source.input.head - 1)
  · have plus : target.input.head - 1 = source.input.head - 1 + 1 := by
      rw [inputNext, advance]
      change source.input.head + 1 - 1 = source.input.head - 1 + 1
      omega
    change (unaryWriteTape (source.input.head - 1)).writeAndMove
      (if next.2.2.2.1 = .right then Γw.one else
        readBackWrite (unaryWriteTape (source.input.head - 1)).read).toΓ
      (if next.2.2.2.1 = .right then .right else
        idleDir (unaryWriteTape (source.input.head - 1)).read) =
        unaryWriteTape (target.input.head - 1)
    simpa [advance, plus, Γw.toΓ] using unaryWriteTape_succ (source.input.head - 1)

/-- In a prepared call, the input stays parked and counters are the sole scratch. -/
def unaryExpansionEntry (input : Tape) (bits : List Bool) : Cfg 1 unaryExpansionTM.Q :=
  unaryExpansionCfg input (indexedReaderEntry [] bits 0)

private theorem positive_reader_input {word bits : List Bool} {cfg : Cfg 1 indexedReaderTM.Q}
    (reached : indexedReaderTM.reaches (indexedReaderEntry word bits 0) cfg) :
    1 ≤ cfg.input.head ∧ cfg.input.read ≠ Γ.start := by
  have cells : ∀ c, indexedReaderTM.reaches (indexedReaderEntry word bits 0) c →
      c.input.cells = (Tape.init (word.map Γ.ofBool)).cells := by
    intro c h
    obtain ⟨time, run⟩ := indexedReaderTM.reaches_to_reachesIn h
    exact input_cells_eq_of_reachesIn run
  induction reached with
  | refl => exact ⟨le_rfl, Tape.init_ofBool_cells_ne_start word 1 (by omega)⟩
  | @tail source target prior step ih =>
    obtain ⟨whereNext, direction, _, _⟩ := indexedReader_input_step step ih.2
    have positive : 1 ≤ target.input.head := by
      rw [whereNext]
      rcases direction with d | d
      · simpa only [d, Tape.move] using ih.1
      · rw [d]
        change 1 ≤ source.input.head + 1
        omega
    exact ⟨positive, by
      rw [Tape.read, cells _ (Relation.ReflTransGen.tail prior step)]
      exact Tape.init_ofBool_cells_ne_start word _ positive⟩

/-- A binary counter of value `v` emits `v` unary marks with only the converted counter
and the resulting unary register in its workspace. -/
theorem unaryExpansion_run (input : Tape) (parked : Parked input) (bits : List Bool)
    (inputLength : ℕ) (fits : input.head ≤ inputLength + 1) :
    let entry := unaryExpansionEntry input bits
    let amount := Nat.fromBitsLE bits
    (∀ c, unaryExpansionTM.reaches entry c →
      c.WithinDecisionSpace inputLength (amount + bits.length + 3)) ∧
    ∃ (finish : Cfg 1 unaryExpansionTM.Q) (time : ℕ),
      time ≤ 2 * (bits.length + 1) * (amount + 1) ∧
      unaryExpansionTM.reachesIn time entry finish ∧ unaryExpansionTM.halted finish ∧
      finish.input = input ∧ finish.output.HasOutput (List.replicate amount true) ∧
      finish.output.cells = (Tape.init ((List.replicate amount true).map Γ.ofBool)).cells := by
  let amount := Nat.fromBitsLE bits
  let word := List.replicate (amount + 1) true
  let source := indexedReaderEntry word bits 0
  let convert := unaryExpansionCfg input
  have sourceEq : convert source = unaryExpansionEntry input bits := rfl
  obtain ⟨target, time, bound, sourceRun, halt, exactOffset⟩ :=
    indexedReader_reaches_offset word bits (by
    simp [word, amount])
  have allowed := (indexedReader_correct word bits 0 (by simp [word, amount])).1
  have safe (cfg : Cfg 1 indexedReaderTM.Q) (h : indexedReaderTM.reaches source cfg) :
      (convert cfg).WithinDecisionSpace inputLength (amount + bits.length + 3) := by
    have heads := allowed cfg h
    have hwork := heads.1.1
    have hinput := heads.1.2
    have wordLength : word.length = amount + 1 := by simp [word]
    rw [wordLength] at hinput
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · change (cfg.work i).head ≤ _
      have := hwork i
      omega
    · change input.head ≤ _
      omega
    · change cfg.input.head - 1 + 1 ≤ _
      omega
  have mapped : ∀ cfg, indexedReaderTM.reaches source cfg →
      SafeMachineTrace unaryExpansionTM.step
        (fun c => c.WithinDecisionSpace inputLength (amount + bits.length + 3))
        (convert source) (convert cfg) := by
    intro cfg h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail prior step ih =>
      obtain ⟨positive, nonmarker⟩ := positive_reader_input prior
      exact ih.tail ⟨unaryExpansion_step input parked step positive nonmarker,
        safe _ prior, safe _ (Relation.ReflTransGen.tail prior step)⟩
  have path := mapped target (TM.reaches_of_reachesIn sourceRun)
  have timed : ∀ {start finish steps}, indexedReaderTM.reaches source start →
      indexedReaderTM.reachesIn steps start finish →
      unaryExpansionTM.reachesIn steps (convert start) (convert finish) := by
    intro start finish steps fromOrigin localRun
    induction localRun with
    | zero => exact .zero
    | step step others ih =>
      obtain ⟨positive, nonmarker⟩ := positive_reader_input fromOrigin
      exact .step (unaryExpansion_step input parked step positive nonmarker)
        (ih (fromOrigin.tail step))
  have stop : unaryExpansionTM.halted (convert target) := halt
  have terminal : unaryExpansionTM.step (convert target) = none := by simp [TM.step, stop]
  rw [← sourceEq]
  refine ⟨path.safe_of_reaches terminal (safe _ Relation.ReflTransGen.refl), convert target,
    time, bound, timed Relation.ReflTransGen.refl sourceRun, stop, rfl, ?_, ?_⟩
  · change (unaryWriteTape (target.input.head - 1)).HasOutput _
    rw [exactOffset, Nat.add_sub_cancel]
    exact (unaryWriteTape_prefix amount).hasOutput
  · change (unaryWriteTape (target.input.head - 1)).cells = _
    rw [exactOffset, Nat.add_sub_cancel]
    rfl

end RelativizedClasses
