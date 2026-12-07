import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Binary.CursorFrames
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.RegisterPhasePlacement
import Mathlib.Tactic.FinCases

/-! # The fixed-state parser for dimensions and instruction addresses -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- The two paired fields of an instruction request. -/
inductive DirectoryPairField
  | shape
  | layer
  deriving DecidableEq

/-- The parser has a single pending digit and reads the tagged final field verbatim. -/
inductive DirectoryParseMode
  | pairFirst (field : DirectoryPairField)
  | pairSecond (field : DirectoryPairField) (bit : Bool)
  | kind
  | wire
  | done
  deriving DecidableEq

/-- There are finitely many modes of the directory request parser. -/
instance : Fintype DirectoryParseMode where
  elems := {.pairFirst .shape, .pairFirst .layer, .pairSecond .shape false,
    .pairSecond .shape true, .pairSecond .layer false, .pairSecond .layer true,
    .kind, .wire, .done}
  complete mode := by
    cases mode with
    | pairFirst field => cases field <;> simp
    | pairSecond field bit => cases field <;> cases bit <;> simp
    | kind => simp
    | wire => simp
    | done => simp

private def DirectoryPairField.slot : DirectoryPairField → Fin 4
  | .shape => 0
  | .layer => 2

private def DirectoryPairField.next : DirectoryPairField → DirectoryParseMode
  | .shape => .kind
  | .layer => .wire

private def directoryDigit (input : Γ) : Option Bool :=
  match input with
  | .zero => some false
  | .one => some true
  | _ => none

private theorem directoryDigit_ofBool (digit : Bool) : directoryDigit (Γ.ofBool digit)
    = some digit := by
  cases digit <;> rfl

private def directoryParseAction (mode : DirectoryParseMode) (input : Γ) :
    DirectoryParseMode × Option (Fin 4 × Bool) × Dir3 :=
  if input = .start then (mode, none, .right)
  else match directoryDigit input with
    | none => (.done, none, .stay)
    | some digit =>
      match mode with
      | .pairFirst field => (.pairSecond field digit, none, .right)
      | .pairSecond field prior =>
        if prior = digit then (.pairFirst field, some (field.slot, digit), .right)
        else (field.next, none, .right)
      | .kind => (if digit then .pairFirst .layer else .done, some (1, digit), .right)
      | .wire => (.wire, some (3, digit), .right)
      | .done => (.done, none, .stay)

private def directoryWrite (selected : Option (Fin 4 × Bool)) (tape : Fin 4) (current : Γ) : Γw :=
  match selected with
  | some (dest, digit) => if tape = dest then Γw.ofBool digit else readBackWrite current
  | none => readBackWrite current

private def directoryMove (selected : Option (Fin 4 × Bool)) (tape : Fin 4) (current : Γ) : Dir3 :=
  match selected with
  | some (dest, _) => if tape = dest then .right else idleDir current
  | none => idleDir current

/-- Four work registers hold shape, query kind, layer, and wire in the usual query encoding. -/
def directoryParseTM : TM 4 where
  Q := DirectoryParseMode
  qstart := .pairFirst .shape
  qhalt := .done
  δ mode input work output :=
    let action := directoryParseAction mode input
    (action.1, fun i => directoryWrite action.2.1 i (work i), readBackWrite output,
      action.2.2, fun i => directoryMove action.2.1 i (work i), idleDir output)
  δ_right_of_start := by
    intro mode input work output
    refine ⟨fun h => by simp [directoryParseAction, h], fun i h => ?_, fun h => by simp [h,
      idleDir]⟩
    generalize (directoryParseAction mode input).2.1 = selected
    cases selected with
    | none => simp [directoryMove, idleDir, h]
    | some pair => cases pair; simp [directoryMove, idleDir, h]

private def directoryWriteFrame (frame : MachineTapes 4) (selected : Option (Fin 4 × Bool)) :
    MachineTapes 4 :=
  match selected with
  | none => frame
  | some (i, bit) => frame.setWork i ((frame.work i).writeAndMove (Γ.ofBool bit) .right)

private def directoryAdvance (frame : MachineTapes 4) (selected : Option (Fin 4 × Bool)) :
    MachineTapes 4 :=
  ⟨frame.input.move .right, (directoryWriteFrame frame selected).work, frame.output⟩

private theorem directoryAdvance_parked {frame : MachineTapes 4} (parked : frame.Parked)
    (selected : Option (Fin 4 × Bool)) :
    (directoryAdvance frame selected).Parked := by
  refine ⟨⟨?_, parked.1.2⟩, ?_, parked.2.2⟩
  · change 1 ≤ frame.input.head + 1
    omega
  · cases selected with
    | none => exact parked.2.1
    | some pair =>
      obtain ⟨i, bit⟩ := pair
      have old := parked.2.1 i
      have written : Parked ((frame.work i).writeAndMove (Γ.ofBool bit) .right) := by
        refine ⟨?_, fun j positive => ?_⟩
        · simp only [Tape.writeAndMove, Tape.move, Tape.write_head]
          omega
        · simp only [Tape.writeAndMove, Tape.move_cells, Tape.write, Nat.ne_of_gt old.1, ↓reduceIte]
          by_cases same : j = (frame.work i).head
          · rw [same, Function.update_self]
            exact Γ.ofBool_ne_start bit
          · rw [Function.update_of_ne same]
            exact old.2 j positive
      exact (frame.setWork_parked parked written).2.1

private theorem directoryParse_step {frame : MachineTapes 4}
    (parked : frame.Parked) {mode next : DirectoryParseMode}
    (live : mode ≠ .done) {selected : Option (Fin 4 × Bool)}
    (advance : directoryParseAction mode frame.input.read = (next, selected, .right)) :
    directoryParseTM.step (frame.atState mode) =
      some ((directoryAdvance frame selected).atState next) := by
  unfold TM.step
  simp only [directoryParseTM, MachineTapes.atState, live, ite_false, advance, Option.some.injEq]
  refine Cfg.ext rfl rfl ?_ parked.2.2.writeAndMove_readBack_idle
  funext i
  change (frame.work i).writeAndMove (directoryWrite selected i (frame.work i).read).toΓ
    (directoryMove selected i (frame.work i).read) = (directoryWriteFrame frame selected).work i
  cases selected with
  | none => exact (parked.2.1 i).writeAndMove_readBack_idle
  | some pair =>
    obtain ⟨dest, bit⟩ := pair
    by_cases chosen : i = dest
    · subst i
      simp only [directoryWrite, directoryMove, directoryWriteFrame, ↓reduceIte,
        Γw.ofBool_toΓ, MachineTapes.setWork_at]
    · simp only [directoryWrite, directoryMove, directoryWriteFrame, chosen, ↓reduceIte]
      rw [MachineTapes.setWork_elsewhere _ chosen _]
      exact (parked.2.1 i).writeAndMove_readBack_idle

private theorem directoryAdvance_selected (frame : MachineTapes 4) (slot : Fin 4) (digit : Bool) :
    (directoryAdvance frame (some (slot, digit))).work slot =
      (frame.work slot).writeAndMove (Γ.ofBool digit) .right :=
  MachineTapes.setWork_at _ _ _

private theorem directoryAdvance_other (frame : MachineTapes 4) (slot target : Fin 4) (digit : Bool)
    (unused : slot ≠ target) :
    (directoryAdvance frame (some (target, digit))).work slot = frame.work slot :=
  MachineTapes.setWork_elsewhere _ unused _

private theorem directoryParse_pairDigits (field : DirectoryPairField) (word tail : List Bool)
    {frame : MachineTapes 4} (parked : frame.Parked)
    (reading : frame.input.HasBinarySuffix (pair word tail))
    {before : List Bool} (writing : (frame.work field.slot).HasBinaryPrefix before) :
    ∃ (finish : MachineTapes 4),
      directoryParseTM.reachesIn (2 * word.length + 2)
        (frame.atState (.pairFirst field)) (finish.atState field.next) ∧
      finish.Parked ∧ finish.input.HasBinarySuffix tail ∧ finish.output = frame.output ∧
      (finish.work field.slot).HasBinaryPrefix (before ++ word) ∧
      (∀ i, i ≠ field.slot → finish.work i = frame.work i) := by
  induction word generalizing before frame with
  | nil =>
    change frame.input.HasBinarySuffix (false :: true :: tail) at reading
    let pending := directoryAdvance frame none
    let finish := directoryAdvance pending none
    have first := reading.read_cons
    have next := reading.move_right_cons
    have second : (pending.input).read = Γ.ofBool true := next.read_cons
    have step1 : directoryParseTM.step (frame.atState (.pairFirst field)) =
        some (pending.atState (.pairSecond field false)) := by
      apply directoryParse_step parked (by simp)
      rw [first]
      rfl
    have step2 : directoryParseTM.step (pending.atState (.pairSecond field false)) =
        some (finish.atState field.next) := by
      apply directoryParse_step (directoryAdvance_parked parked none) (by simp)
      rw [second]
      rfl
    refine ⟨finish, .step step1 (.step step2 .zero),
      directoryAdvance_parked (directoryAdvance_parked parked none) none, next.move_right_cons,
      rfl, ?_, fun _ _ => rfl⟩
    rw [List.append_nil]
    exact writing
  | cons bit word ih =>
    rw [pair_cons_eq] at reading
    let pending := directoryAdvance frame none
    let copied := directoryAdvance pending (some (field.slot, bit))
    have parkedPending := directoryAdvance_parked parked none
    have parkedCopy := directoryAdvance_parked parkedPending (some (field.slot, bit))
    have first := reading.read_cons
    have next := reading.move_right_cons
    have second : pending.input.read = Γ.ofBool bit := next.read_cons
    have step1 : directoryParseTM.step (frame.atState (.pairFirst field)) =
        some (pending.atState (.pairSecond field bit)) := by
      apply directoryParse_step parked (by simp)
      rw [first]
      simp [directoryParseAction, directoryDigit_ofBool, Γ.ofBool_ne_start]
    have step2 : directoryParseTM.step (pending.atState (.pairSecond field bit)) =
        some (copied.atState (.pairFirst field)) := by
      apply directoryParse_step parkedPending (by simp)
      rw [second]
      simp [directoryParseAction, directoryDigit_ofBool, Γ.ofBool_ne_start]
    have copiedWord : (copied.work field.slot).HasBinaryPrefix (before ++ [bit]) := by
      rw [directoryAdvance_selected]
      exact Tape.hasBinaryPrefix_write_bit bit writing
    obtain ⟨finish, rest, safe, packet, output, stored, outside⟩ :=
      ih parkedCopy next.move_right_cons copiedWord
    refine ⟨finish, ?_, safe, packet, output, ?_, ?_⟩
    · have elapsed : 2 * (bit :: word).length + 2 = (2 * word.length + 2) + 1 + 1 := by
        simp only [List.length_cons]
        omega
      rw [elapsed]
      exact .step step1 (.step step2 rest)
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using stored
    · intro i untouched
      rw [outside i untouched, directoryAdvance_other _ _ _ _ untouched]
      rfl

private theorem directoryParse_wireDigits (word : List Bool)
    {frame : MachineTapes 4} (parked : frame.Parked)
    (reading : frame.input.HasBinarySuffix word)
    {before : List Bool} (writing : (frame.work 3).HasBinaryPrefix before) :
    ∃ (finish : MachineTapes 4),
      directoryParseTM.reachesIn (word.length + 1)
        (frame.atState .wire) (finish.atState .done) ∧
      finish.Parked ∧ finish.output = frame.output ∧
      (finish.work 3).HasBinaryPrefix (before ++ word) ∧
      (∀ i, i ≠ 3 → finish.work i = frame.work i) := by
  induction word generalizing before frame with
  | nil =>
    have ended : directoryParseTM.step (frame.atState .wire) =
        some (frame.atState .done) := by
      unfold TM.step
      simp only [directoryParseTM, MachineTapes.atState, reduceCtorEq, ite_false,
        directoryParseAction, reading.read_nil, directoryDigit, directoryWrite, directoryMove,
        Option.some.injEq]
      exact Cfg.ext rfl rfl (funext fun i => (parked.2.1 i).writeAndMove_readBack_idle)
        parked.2.2.writeAndMove_readBack_idle
    refine ⟨frame, .step ended .zero, parked, rfl, ?_, fun _ _ => rfl⟩
    simpa only [List.append_nil] using writing
  | cons bit word ih =>
    let copied := directoryAdvance frame (some (3, bit))
    have step : directoryParseTM.step (frame.atState .wire) = some (copied.atState .wire) := by
      apply directoryParse_step parked (by simp)
      rw [reading.read_cons]
      simp [directoryParseAction, directoryDigit_ofBool, Γ.ofBool_ne_start]
    have copiedWord : (copied.work 3).HasBinaryPrefix (before ++ [bit]) := by
      rw [directoryAdvance_selected]
      exact Tape.hasBinaryPrefix_write_bit bit writing
    obtain ⟨finish, more, safe, output, stored, outside⟩ :=
      ih (directoryAdvance_parked parked _) reading.move_right_cons copiedWord
    refine ⟨finish, .step step more, safe, output, ?_, ?_⟩
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using stored
    · intro i untouched
      rw [outside i untouched, directoryAdvance_other _ _ _ _ untouched]

/-- The tagged query payload has either no addresses or a paired layer and wire. -/
def directoryQueryWord : Option (List Bool × List Bool) → List Bool
  | none => [false]
  | some (layer, wire) => true :: pair layer wire

/-- Park the decoded shape, tag, layer, and wire in four fixed registers. -/
def directoryFields (shape : List Bool) (query : Option (List Bool × List Bool)) :
    Fin 4 → List Bool :=
  fun i =>
    if i = 0 then shape
    else if i = 1 then [query.isSome]
    else if i = 2 then (query.map Prod.fst).getD []
    else (query.map Prod.snd).getD []


private theorem directoryParse_kindStep {frame : MachineTapes 4} (parked : frame.Parked)
    (kind : Bool) {rest : List Bool} (reading : frame.input.HasBinarySuffix (kind :: rest)) :
    directoryParseTM.step (frame.atState .kind) =
      some ((directoryAdvance frame (some (1, kind))).atState
        (if kind then .pairFirst .layer else .done)) := by
  apply directoryParse_step parked (by simp)
  rw [reading.read_cons]
  cases kind <;> rfl

/-- The parser consumes only the declared query word and gives exact written register contents. -/
theorem directoryParse_trace (shape : List Bool) (query : Option (List Bool × List Bool)) :
    let packet := pair shape (directoryQueryWord query)
    let entry : MachineTapes 4 := ⟨registerWord packet, fun _ => parkedBlank, parkedBlank⟩
    ∃ (duration : ℕ) (finish : MachineTapes 4), duration ≤ packet.length + 1 ∧
      directoryParseTM.reachesIn duration (entry.atState directoryParseTM.qstart)
        (finish.atState directoryParseTM.qhalt) ∧ finish.Parked ∧ finish.output = parkedBlank ∧
      ∀ i, (finish.work i).HasBinaryPrefix (directoryFields shape query i) := by
  let packet := pair shape (directoryQueryWord query)
  let entry : MachineTapes 4 := ⟨registerWord packet, fun _ => parkedBlank, parkedBlank⟩
  have parked : entry.Parked :=
    ⟨registerWord_parked packet, fun _ => parked_parkedBlank, parked_parkedBlank⟩
  have input : entry.input.HasBinarySuffix packet := Tape.init_move_right_hasBinarySuffix packet
  have blank (i : Fin 4) : (entry.work i).HasBinaryPrefix [] :=
    Tape.init_nil_move_right_hasBinaryPrefix_nil
  obtain ⟨middle, shapeRun, middleParked, tagSource, middleOutput, shapeWritten, middleRest⟩ :=
    directoryParse_pairDigits .shape shape (directoryQueryWord query) parked input (blank 0)
  have shapeCode : (middle.work 0).HasBinaryPrefix shape := by
    simpa only [DirectoryPairField.slot, List.nil_append] using shapeWritten
  have tagBlank : (middle.work 1).HasBinaryPrefix [] := by
    rw [middleRest 1 (by decide)]
    exact blank 1
  cases query with
  | none =>
    let finish := directoryAdvance middle (some (1, false))
    have kind := directoryParse_kindStep middleParked false tagSource
    have finishParked := directoryAdvance_parked middleParked (some (1, false))
    have trace := TM.reachesIn_trans directoryParseTM shapeRun (TM.reachesIn.step kind .zero)
    have count : 2 * shape.length + 2 + (0 + 1) ≤ packet.length + 1 := by
      simp [packet, directoryQueryWord]
    refine ⟨_, finish, count, trace, finishParked, middleOutput, fun i => ?_⟩
    fin_cases i
    · change (finish.work 0).HasBinaryPrefix shape
      rw [show finish.work 0 = middle.work 0 from directoryAdvance_other _ _ _ _ (by decide)]
      exact shapeCode
    · change (finish.work 1).HasBinaryPrefix [false]
      rw [show finish.work 1 = _ from directoryAdvance_selected _ _ _]
      exact Tape.hasBinaryPrefix_write_bit false tagBlank
    · change (finish.work 2).HasBinaryPrefix []
      rw [show finish.work 2 = middle.work 2 from directoryAdvance_other _ _ _ _ (by decide),
        middleRest 2 (by decide)]
      exact blank 2
    · change (finish.work 3).HasBinaryPrefix []
      rw [show finish.work 3 = middle.work 3 from directoryAdvance_other _ _ _ _ (by decide),
        middleRest 3 (by decide)]
      exact blank 3
  | some codes =>
    obtain ⟨layer, wire⟩ := codes
    let ready := directoryAdvance middle (some (1, true))
    have kind := directoryParse_kindStep middleParked true tagSource
    have readyParked := directoryAdvance_parked middleParked (some (1, true))
    have layerBlank : (ready.work 2).HasBinaryPrefix [] := by
      rw [show ready.work 2 = middle.work 2 from directoryAdvance_other _ _ _ _ (by decide),
        middleRest 2 (by decide)]
      exact blank 2
    obtain ⟨later, layerRun, laterParked, wireSource, laterOutput, layerWritten, laterRest⟩ :=
      directoryParse_pairDigits .layer layer wire readyParked tagSource.move_right_cons layerBlank
    have wireBlank : (later.work 3).HasBinaryPrefix [] := by
      rw [laterRest 3 (by decide),
        show ready.work 3 = middle.work 3 from directoryAdvance_other _ _ _ _ (by decide),
        middleRest 3 (by decide)]
      exact blank 3
    obtain ⟨finish, wireRun, finishParked, finishOutput, wireWritten, finishRest⟩ :=
      directoryParse_wireDigits wire laterParked wireSource wireBlank
    have trace := TM.reachesIn_trans directoryParseTM shapeRun
      (TM.reachesIn.step kind (TM.reachesIn_trans directoryParseTM layerRun wireRun))
    have count : 2 * shape.length + 2 + (2 * layer.length + 2 + (wire.length + 1) + 1) ≤
        packet.length + 1 := by
      simp only [packet, directoryQueryWord, pair_length, List.length_cons]
      omega
    refine ⟨_, finish, count, trace, finishParked,
      finishOutput.trans (laterOutput.trans middleOutput), fun i => ?_⟩
    fin_cases i
    · change (finish.work 0).HasBinaryPrefix shape
      rw [finishRest 0 (by decide), laterRest 0 (by decide),
        show ready.work 0 = middle.work 0 from directoryAdvance_other _ _ _ _ (by decide)]
      exact shapeCode
    · change (finish.work 1).HasBinaryPrefix [true]
      rw [finishRest 1 (by decide), laterRest 1 (by decide),
        show ready.work 1 = _ from directoryAdvance_selected _ _ _]
      exact Tape.hasBinaryPrefix_write_bit true tagBlank
    · change (finish.work 2).HasBinaryPrefix layer
      rw [finishRest 2 (by decide)]
      simpa only [DirectoryPairField.slot, List.nil_append] using layerWritten
    · change (finish.work 3).HasBinaryPrefix wire
      simpa only [List.nil_append] using wireWritten


end RelativizedClasses
