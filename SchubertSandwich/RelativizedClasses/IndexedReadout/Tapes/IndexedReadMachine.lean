import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.IndexedReadControl

/-! # Space and offset guarantees for the indexed bit reader -/

namespace RelativizedClasses

open Complexity

private def readerTapeBound (inputLength width : ℕ) (cfg : Cfg 1 indexedReaderTM.Q) : Prop :=
  cfg.WithinDecisionSpace inputLength (width + 1) ∧ cfg.input.head ≤ inputLength

private theorem indexedReaderCfg_bounded {inputLength width head : ℕ}
    {input output : Tape} {bits : List Bool} {state : IndexedReaderControl}
    (head_le : head ≤ width + 1) (input_le : input.head ≤ inputLength)
    (output_le : output.head ≤ width + 2) :
    readerTapeBound inputLength width (indexedReaderCfg state input bits head output) := by
  refine ⟨⟨⟨fun _ => head_le, ?_⟩, output_le⟩, input_le⟩
  change input.head ≤ inputLength + (width + 1) + 1
  omega

private theorem indexedReader_rewind_trace (bits : List Bool) {inputLength position : ℕ}
    {input output : Tape} (hin : input.read ≠ Γ.start) (hout : output.read ≠ Γ.start)
    (head_le : position ≤ bits.length + 1) (input_le : input.head ≤ inputLength)
    (output_le : output.head ≤ bits.length + 2) :
    indexedReaderTM.reachesIn (position + 1)
        (indexedReaderCfg .rewind input bits position output)
        (indexedReaderCfg .borrow input bits 1 output) ∧
      SafeMachineTrace indexedReaderTM.step (readerTapeBound inputLength bits.length)
        (indexedReaderCfg .rewind input bits position output)
        (indexedReaderCfg .borrow input bits 1 output) := by
  induction position with
  | zero =>
    have first := indexedReader_rewind_step_start bits hin hout
    exact ⟨.step first .zero, Relation.ReflTransGen.single
      ⟨first, indexedReaderCfg_bounded head_le input_le output_le,
      indexedReaderCfg_bounded (by omega) input_le output_le⟩⟩
  | succ position ih =>
    have lower : position ≤ bits.length + 1 := by omega
    have first := indexedReader_rewind_step_left bits position hin hout
    have tail := ih lower
    exact ⟨.step first tail.1, Relation.ReflTransGen.head
      ⟨first, indexedReaderCfg_bounded head_le input_le output_le,
      indexedReaderCfg_bounded lower input_le output_le⟩ tail.2⟩

private theorem indexedReader_flip_zeroes (count : ℕ) (before after : List Bool)
    {width inputLength : ℕ} {input output : Tape}
    (hin : input.read ≠ Γ.start) (hout : output.read ≠ Γ.start)
    (fits : before.length + count + after.length ≤ width)
    (input_le : input.head ≤ inputLength) (output_le : output.head ≤ width + 2) :
    indexedReaderTM.reachesIn count
        (indexedReaderCfg .borrow input (before ++ List.replicate count false ++ after)
          (before.length + 1) output)
        (indexedReaderCfg .borrow input (before ++ List.replicate count true ++ after)
          (before.length + count + 1) output) ∧
      SafeMachineTrace indexedReaderTM.step (readerTapeBound inputLength width)
        (indexedReaderCfg .borrow input (before ++ List.replicate count false ++ after)
          (before.length + 1) output)
        (indexedReaderCfg .borrow input (before ++ List.replicate count true ++ after)
          (before.length + count + 1) output) := by
  induction count generalizing before with
  | zero =>
    simp only [List.replicate_zero, List.append_nil, Nat.add_zero]
    exact ⟨.zero, Relation.ReflTransGen.refl⟩
  | succ count ih =>
    let pending := List.replicate count false ++ after
    have step : indexedReaderTM.step
        (indexedReaderCfg .borrow input (before ++ false :: pending) (before.length + 1) output) =
        some (indexedReaderCfg .borrow input (before ++ true :: pending)
          (before.length + 2) output) := by
      have inside : before.length < (before ++ false :: pending).length := by simp
      have zeroBit : (before ++ false :: pending)[before.length] = false :=
        List.getElem_of_append rfl rfl
      have moved := indexedReader_borrow_step_zero inside zeroBit hin hout
      simpa using moved
    have tailFits : (before ++ [true]).length + count + after.length ≤ width := by
      simp only [List.length_append, List.length_singleton]
      omega
    have more := ih (before ++ [true]) tailFits
    simp only [List.replicate_succ, List.append_assoc, List.cons_append]
    have nextIndex : before.length + 1 + 1 = before.length + 2 := by omega
    have continuation := more
    simp only [SafeMachineTrace, List.append_assoc, List.nil_append, List.cons_append,
      Nat.add_right_comm _ 1 count,
      List.length_append, List.length_singleton, nextIndex] at continuation
    refine ⟨.step step continuation.1, Relation.ReflTransGen.head ⟨step, ?_, ?_⟩ continuation.2⟩
    · exact indexedReaderCfg_bounded (by omega) input_le output_le
    · exact indexedReaderCfg_bounded (by omega) input_le output_le

private theorem indexedReader_decrement_trace {bits lower : List Bool}
    (borrow : binaryBorrow bits = some lower) {inputLength : ℕ} {input output : Tape}
    (hin : input.read ≠ Γ.start) (hmoved : (input.move .right).read ≠ Γ.start)
    (hout : output.read ≠ Γ.start) (input_le : input.head + 1 ≤ inputLength)
    (output_le : output.head ≤ bits.length + 2) :
    ∃ time ≤ 2 * bits.length,
      indexedReaderTM.reachesIn time
        (indexedReaderCfg .borrow input bits 1 output)
        (indexedReaderCfg .borrow (input.move .right) lower 1 output) ∧
      SafeMachineTrace indexedReaderTM.step (readerTapeBound inputLength bits.length)
        (indexedReaderCfg .borrow input bits 1 output)
        (indexedReaderCfg .borrow (input.move .right) lower 1 output) := by
  obtain ⟨count, high, bshape, lshape⟩ := binaryBorrow_some_shape borrow
  let ones := List.replicate count true
  have length_eq : lower.length = bits.length := (binaryBorrow_spec borrow).1.symm
  have head_lt : count < (ones ++ true :: high).length := by
    simp [ones]
  have bit_one : (ones ++ true :: high)[count] = true :=
    List.getElem_of_append rfl (by simp [ones])
  have moved : indexedReaderTM.step (indexedReaderCfg .borrow input
      (ones ++ true :: high) (count + 1) output) =
      some (indexedReaderCfg .rewind (input.move .right) lower count output) := by
    have update : (ones ++ true :: high).set count false = lower := by
      rw [List.set_append_right _ _ (by simp [ones]), lshape]
      simp [ones]
    simpa only [update] using indexedReader_borrow_step_one head_lt bit_one hout
  have zeros := indexedReader_flip_zeroes count [] (true :: high) hin hout
    (width := bits.length) (inputLength := inputLength) (by simp [bshape]) (by omega) output_le
  have flipTrace : SafeMachineTrace indexedReaderTM.step (readerTapeBound inputLength bits.length)
      (indexedReaderCfg .borrow input bits 1 output)
      (indexedReaderCfg .borrow input (ones ++ true :: high) (count + 1) output) := by
    simpa only [bshape, ones, List.nil_append, List.length_nil, Nat.zero_add] using zeros.2
  have flipTimed : indexedReaderTM.reachesIn count
      (indexedReaderCfg .borrow input bits 1 output)
      (indexedReaderCfg .borrow input (ones ++ true :: high) (count + 1) output) := by
    simpa only [bshape, ones, List.nil_append, List.length_nil, Nat.zero_add] using zeros.1
  have count_le : count + 1 ≤ bits.length := by
    simp only [bshape, List.length_append, List.length_replicate, List.length_cons]
    omega
  have room : count ≤ lower.length + 1 := by omega
  have resume := indexedReader_rewind_trace lower hmoved hout room input_le
    (output_le := by rw [length_eq]; exact output_le)
  rw [length_eq] at resume
  refine ⟨count + ((count + 1) + 1), by omega,
    TM.reachesIn_trans _ flipTimed (.step moved resume.1),
    flipTrace.trans (Relation.ReflTransGen.head ⟨moved, ?_, ?_⟩ resume.2)⟩
  · exact indexedReaderCfg_bounded (width := bits.length) (by omega) (by omega) output_le
  · exact indexedReaderCfg_bounded (by omega) input_le output_le

private theorem indexedReader_zero_trace {bits : List Bool} (borrow : binaryBorrow bits = none)
    {inputLength : ℕ} {input output : Tape} {value : Bool}
    (hin : input.read = Γ.ofBool value) (hout : output.read ≠ Γ.start)
    (input_le : input.head ≤ inputLength) (output_le : output.head ≤ bits.length + 2) :
    ∃ finish, indexedReaderTM.halted finish ∧
      indexedReaderTM.reachesIn (bits.length + 1)
        (indexedReaderCfg .borrow input bits 1 output) finish ∧
      SafeMachineTrace indexedReaderTM.step (readerTapeBound inputLength bits.length)
        (indexedReaderCfg .borrow input bits 1 output) finish ∧
      finish.output = output.write (Γ.ofBool value) ∧ finish.input = input := by
  let width := bits.length
  let ones := List.replicate width true
  have bshape : bits = List.replicate width false := binaryBorrow_none_shape borrow
  have flipped := indexedReader_flip_zeroes width [] [] (hin.trans_ne (Γ.ofBool_ne_start value))
    hout (width := width) (inputLength := inputLength) (by simp) input_le output_le
  have flipTrace : SafeMachineTrace indexedReaderTM.step (readerTapeBound inputLength width)
      (indexedReaderCfg .borrow input bits 1 output)
      (indexedReaderCfg .borrow input ones (width + 1) output) := by
    simpa only [bshape, ones, List.nil_append, List.append_nil, List.length_nil, Nat.zero_add]
      using flipped.2
  have flipTimed : indexedReaderTM.reachesIn width
      (indexedReaderCfg .borrow input bits 1 output)
      (indexedReaderCfg .borrow input ones (width + 1) output) := by
    simpa only [bshape, ones, List.nil_append, List.append_nil, List.length_nil, Nat.zero_add]
      using flipped.1
  have stopped : indexedReaderTM.step (indexedReaderCfg .borrow input ones (width + 1) output) =
      some (indexedReaderCfg .halt input ones (width + 1) (output.write (Γ.ofBool value))) := by
    simpa only [ones, List.length_replicate] using indexedReader_borrow_step_blank ones hin hout
  refine ⟨_, rfl, TM.reachesIn_trans _ flipTimed (.step stopped .zero),
    flipTrace.tail ⟨stopped, ?_, ?_⟩, rfl, rfl⟩
  · exact indexedReaderCfg_bounded le_rfl input_le output_le
  · exact indexedReaderCfg_bounded le_rfl input_le (by rwa [Tape.write_head])

private theorem indexedReader_trace (word bits : List Bool) (start : ℕ)
    (inside : start + Nat.fromBitsLE bits < word.length) :
    ∃ (finish : Cfg 1 indexedReaderTM.Q) (time : ℕ),
      time ≤ 2 * (bits.length + 1) * (Nat.fromBitsLE bits + 1) ∧
      indexedReaderTM.reachesIn time
        (indexedReaderCfg .borrow (indexedCounterTape word (start + 1)) bits 1
          (indexedCounterTape [] 1)) finish ∧
      indexedReaderTM.halted finish ∧
      SafeMachineTrace indexedReaderTM.step (readerTapeBound word.length bits.length)
        (indexedReaderCfg .borrow (indexedCounterTape word (start + 1)) bits 1
          (indexedCounterTape [] 1)) finish ∧
      finish.output.cells 1 = Γ.ofBool word[start + Nat.fromBitsLE bits] ∧
      finish.output.cells 2 = Γ.blank ∧
      finish.input.head = start + Nat.fromBitsLE bits + 1 ∧ finish.output.head = 1 := by
  let input := indexedCounterTape word (start + 1)
  let output := indexedCounterTape [] 1
  have hs : start < word.length := by omega
  have hout : output.read ≠ Γ.start := by simp [output, indexedCounterTape, Tape.read]
  have hin : input.read ≠ Γ.start := by
    rw [indexedCounterTape_read hs]
    exact Γ.ofBool_ne_start _
  have outputBound : output.head ≤ bits.length + 2 := by
    change 1 ≤ bits.length + 2
    omega
  cases borrow : binaryBorrow bits with
  | none =>
    have zero := (binaryBorrow_eq_none bits).1 borrow
    obtain ⟨finish, halt, timed, path, endTape, sameInput⟩ := indexedReader_zero_trace borrow
      (indexedCounterTape_read hs) hout (show start + 1 ≤ word.length by omega) outputBound
    refine ⟨finish, bits.length + 1, ?_, timed, halt, path, ?_, ?_, ?_, ?_⟩
    · rw [zero, Nat.zero_add, Nat.mul_one]
      omega
    · simp [endTape, output, indexedCounterTape, Tape.write, zero]
    · simp [endTape, output, indexedCounterTape, Tape.write]
    · simp [sameInput, indexedCounterTape, zero]
    · simp [endTape, Tape.write_head, output, indexedCounterTape]
  | some lower =>
    obtain ⟨width, decrease⟩ := binaryBorrow_spec borrow
    have stillInside : start + 1 + Nat.fromBitsLE lower < word.length := by omega
    have moved : (input.move .right).read ≠ Γ.start := by
      rw [show input.move .right = indexedCounterTape word (start + 1 + 1) from rfl,
        indexedCounterTape_read (by omega : start + 1 < word.length)]
      exact Γ.ofBool_ne_start _
    obtain ⟨spent, spentBound, firstRun, first⟩ :=
      indexedReader_decrement_trace borrow hin moved hout
        (show start + 1 + 1 ≤ word.length by omega) outputBound
    obtain ⟨finish, later, laterBound, laterRun, halt, rest, verdict, blank,
      finalHead, outputHead⟩ :=
      indexedReader_trace word lower (start + 1) stillInside
    rw [← width] at rest
    have elapsed : spent + later ≤ 2 * (bits.length + 1) * (Nat.fromBitsLE bits + 1) := by
      rw [← width] at laterBound
      rw [decrease, Nat.mul_succ]
      omega
    refine ⟨finish, spent + later, elapsed, TM.reachesIn_trans _ firstRun laterRun,
      halt, first.trans rest, ?_, blank, by omega, outputHead⟩
    have index_eq : start + 1 + Nat.fromBitsLE lower = start + Nat.fromBitsLE bits := by omega
    have bit_eq : word[start + 1 + Nat.fromBitsLE lower] =
        word[start + Nat.fromBitsLE bits] := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem stillInside, ← List.getElem?_eq_getElem inside, index_eq]
    rw [verdict, bit_eq]
termination_by Nat.fromBitsLE bits
decreasing_by omega

/-- The reader's prepared configuration has the counter and verdict tapes parked at cell one. -/
def indexedReaderEntry (word bits : List Bool) (start : ℕ) : Cfg 1 indexedReaderTM.Q :=
  indexedReaderCfg .borrow (indexedCounterTape word (start + 1)) bits 1
    (indexedCounterTape [] 1)

/-- In a prepared configuration, the reader returns the indexed literal while charging only
the little-endian address word and its terminating blank as workspace. -/
theorem indexedReader_correct (word bits : List Bool) (start : ℕ)
    (inside : start + Nat.fromBitsLE bits < word.length) :
    (∀ c, indexedReaderTM.reaches (indexedReaderEntry word bits start) c →
      c.WithinDecisionSpace word.length (bits.length + 1)) ∧
    ∃ finish, indexedReaderTM.reaches (indexedReaderEntry word bits start) finish ∧
      indexedReaderTM.halted finish ∧
      finish.output.HasOutput [word[start + Nat.fromBitsLE bits]] ∧ finish.output.head = 1 := by
  obtain ⟨finish, _, _, _, halt, path, value, blank, _, verdictHead⟩ :=
    indexedReader_trace word bits start inside
  have stopped : indexedReaderTM.step finish = none := by
    simp [TM.step, halt]
  have initialBound : readerTapeBound word.length bits.length
      (indexedReaderCfg .borrow (indexedCounterTape word (start + 1)) bits 1
        (indexedCounterTape [] 1)) :=
    indexedReaderCfg_bounded (by omega) (show start + 1 ≤ word.length by omega)
      (show 1 ≤ bits.length + 2 by omega)
  refine ⟨fun c h => (path.safe_of_reaches stopped initialBound c h).1,
    ⟨finish, ?_, halt, ?_, verdictHead⟩⟩
  · unfold TM.reaches
    unfold SafeMachineTrace at path
    exact Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ path
  · refine ⟨fun index insideList => ?_, blank⟩
    have first : index = 0 := Nat.lt_one_iff.mp insideList
    subst index
    exact value

/-- The indexed literal can be returned to a scratch tape without writing the real output. -/
theorem indexedReader_outputOnWork (word bits : List Bool) (start : ℕ)
    (inside : start + Nat.fromBitsLE bits < word.length) :
    let reader := indexedReaderTM.retargetOutput
    let entry := indexedReaderTM.retargetCfg (indexedReaderEntry word bits start)
    (∀ c, reader.reaches entry c → c.WithinDecisionSpace word.length (bits.length + 2)) ∧
    ∃ finish, reader.reaches entry finish ∧ reader.halted finish ∧
      (finish.work (Fin.last 1)).HasOutput [word[start + Nat.fromBitsLE bits]] ∧
      (finish.work (Fin.last 1)).head = 1 ∧ finish.output = TM.parkedBlank := by
  obtain ⟨bound, finish, reached, halt, answer, verdictHead⟩ :=
    indexedReader_correct word bits start inside
  obtain ⟨steps, trace⟩ := indexedReaderTM.reaches_to_reachesIn reached
  have moved := indexedReaderTM.retargetOutput_reachesIn_retargetCfg_frame trace
  refine ⟨indexedReaderTM.retargetOutput_keepsWindow_of_reaches _ bound,
    ⟨_, TM.reaches_of_reachesIn moved, halt, ?_, ?_, rfl⟩⟩
  · rw [TM.retargetCfg_work_last]
    exact answer
  · rw [TM.retargetCfg_work_last]
    exact verdictHead

/-- On positive input cells the counter advances the read-only head zero or one time per step. -/
theorem indexedReader_input_step {before after : Cfg 1 indexedReaderTM.Q}
    (step : indexedReaderTM.step before = some after) (nonmarker : before.input.read ≠ Γ.start) :
    let update := indexedReaderTM.δ before.state Γ.one (fun i => (before.work i).read) Γ.blank
    after.input = before.input.move update.2.2.2.1 ∧
    (update.2.2.2.1 = .stay ∨ update.2.2.2.1 = .right) ∧
    after.state = update.1 ∧
    after.work = fun i => (before.work i).writeAndMove (update.2.1 i).toΓ (update.2.2.2.2.1 i) := by
  have active : before.state ≠ indexedReaderTM.qhalt := TM.state_ne_qhalt_of_step step
  simp only [TM.step, active, ite_false, Option.some.injEq] at step
  rw [← step]
  cases state : before.state <;> cases bank : (before.work (0 : Fin 1)).read <;>
    simp [indexedReaderTM, bank, TM.idleDir, nonmarker]

/-- A complete countdown stops at the precise head offset. -/
theorem indexedReader_reaches_offset (word bits : List Bool)
    (inside : Nat.fromBitsLE bits < word.length) :
    ∃ (finish : Cfg 1 indexedReaderTM.Q) (time : ℕ),
      time ≤ 2 * (bits.length + 1) * (Nat.fromBitsLE bits + 1) ∧
      indexedReaderTM.reachesIn time (indexedReaderEntry word bits 0) finish ∧
      indexedReaderTM.halted finish ∧ finish.input.head = Nat.fromBitsLE bits + 1 := by
  obtain ⟨finish, time, duration, run, halt, _, _, _, atOffset, _⟩ :=
    indexedReader_trace word bits 0 (by simpa)
  exact ⟨finish, time, duration, run, halt, by simpa using atOffset⟩

end RelativizedClasses
