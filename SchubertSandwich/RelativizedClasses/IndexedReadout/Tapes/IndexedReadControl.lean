import SchubertSandwich.RelativizedClasses.IndexedParallel
import Complexitylib.Mathlib.NatBits
import Complexitylib.Models.TuringMachine.Combinators.Internal.Generic
import Complexitylib.Models.TuringMachine.Combinators.Internal.RetargetWindow

/-! # Reading a bit at a binary offset

A read-only input head advances once per successful decrement of a little-endian counter.
The counter tape never extends past its original width and its first trailing blank.
-/

namespace RelativizedClasses

open Complexity

/-- A run whose source and target at every step satisfy the same safety predicate. -/
def SafeMachineTrace {State : Type*} (step : State → Option State) (safe : State → Prop) :
    State → State → Prop :=
  Relation.ReflTransGen fun source target =>
    step source = some target ∧ safe source ∧ safe target

/-- A safe terminating run covers every reachable prefix of the deterministic machine. -/
theorem SafeMachineTrace.safe_of_reaches {State : Type*} {step : State → Option State}
    {safe : State → Prop} {start finish : State}
    (run : SafeMachineTrace step safe start finish) (halt : step finish = none)
    (initial : safe start) :
    ∀ target, Relation.ReflTransGen (fun a b => step a = some b) start target → safe target := by
  induction run using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro target reachesTarget
    rcases reachesTarget.cases_head with h | ⟨next, move, _⟩
    · exact h ▸ initial
    · rw [halt] at move
      contradiction
  | head first _ suffix =>
    intro target reachesTarget
    rcases reachesTarget.cases_head with h | ⟨next, move, rest⟩
    · exact h ▸ initial
    · have next_eq := Option.some.inj (move.symm.trans first.1)
      subst next
      exact suffix first.2.2 target rest

/-- Subtract one from a little-endian counter, failing precisely at zero. -/
def binaryBorrow : List Bool → Option (List Bool)
  | [] => none
  | true :: bits => some (false :: bits)
  | false :: bits => (binaryBorrow bits).map (true :: ·)

/-- A successful borrow preserves the width and decreases the represented number by one. -/
theorem binaryBorrow_spec {old new : List Bool} (borrow : binaryBorrow old = some new) :
    old.length = new.length ∧ Nat.fromBitsLE old = Nat.fromBitsLE new + 1 := by
  induction old generalizing new with
  | nil => simp [binaryBorrow] at borrow
  | cons bit rest ih =>
    cases bit with
    | true =>
      have enew : false :: rest = new := Option.some.inj borrow
      subst new
      simp [Nat.fromBitsLE_cons, Nat.add_comm]
    | false =>
      cases h : binaryBorrow rest with
      | none => simp [binaryBorrow, h] at borrow
      | some tail =>
        have enew : true :: tail = new := by simpa [binaryBorrow, h] using borrow
        subst new
        obtain ⟨hlen, value⟩ := ih h
        simp only [List.length_cons, hlen, true_and, Nat.fromBitsLE_cons, Bool.false_eq_true,
          ite_false, ite_true, Nat.zero_add]
        omega

/-- Failure to find a one is equivalent to the counter representing zero. -/
theorem binaryBorrow_eq_none (bits : List Bool) :
    binaryBorrow bits = none ↔ Nat.fromBitsLE bits = 0 := by
  induction bits with
  | nil => simp [binaryBorrow, Nat.fromBitsLE, Nat.fromBits]
  | cons bit rest ih =>
    cases bit <;> simp [binaryBorrow, Nat.fromBitsLE_cons, ih]

/-- A successful borrow flips the initial zeros and the next one. -/
theorem binaryBorrow_some_shape {old new : List Bool}
    (borrow : binaryBorrow old = some new) :
    ∃ run : ℕ, ∃ high : List Bool,
      old = List.replicate run false ++ true :: high ∧
      new = List.replicate run true ++ false :: high := by
  induction old generalizing new with
  | nil => simp [binaryBorrow] at borrow
  | cons bit rest ih =>
    cases bit with
    | true =>
      exact ⟨0, rest, rfl, (Option.some.inj borrow).symm⟩
    | false =>
      cases value : binaryBorrow rest with
      | none => simp [binaryBorrow, value] at borrow
      | some tail =>
        have changed : new = true :: tail := (by simpa [binaryBorrow, value] using borrow.symm)
        obtain ⟨run, high, before, after⟩ := ih value
        exact ⟨run + 1, high, by simp [List.replicate_succ, before],
          by simp [List.replicate_succ, changed, after]⟩

/-- A counter is all zeros whenever borrowing fails. -/
theorem binaryBorrow_none_shape {old : List Bool}
    (borrow : binaryBorrow old = none) :
    old = List.replicate old.length false := by
  induction old with
  | nil => rfl
  | cons bit rest ih =>
    cases bit with
    | true => simp [binaryBorrow] at borrow
    | false =>
      have fails : binaryBorrow rest = none := by simpa [binaryBorrow] using borrow
      simpa [List.replicate_succ] using congrArg (false :: ·) (ih fails)

/-- A counter on a tape with the indicated head position. -/
def indexedCounterTape (bits : List Bool) (position : ℕ) : Tape :=
  { Tape.init (bits.map Γ.ofBool) with head := position }

/-- An in-range counter cell reads its encoded Boolean. -/
theorem indexedCounterTape_read {bits : List Bool} {index : ℕ}
    (inside : index < bits.length) :
    (indexedCounterTape bits (index + 1)).read = Γ.ofBool bits[index] :=
  Tape.init_ofBool_cells_lt bits index inside

private theorem indexedCounterTape_read_blank {bits : List Bool} {index : ℕ}
    (outside : bits.length ≤ index) :
    (indexedCounterTape bits (index + 1)).read = Γ.blank :=
  Tape.init_ofBool_cells_ge bits index outside

private theorem indexedCounterTape_write {bits : List Bool} {index : ℕ}
    (inside : index < bits.length) (bit : Bool) :
    (indexedCounterTape bits (index + 1)).write (Γ.ofBool bit) =
      indexedCounterTape (bits.set index bit) (index + 1) := by
  unfold Tape.write
  simp only [indexedCounterTape, Nat.succ_ne_zero, ite_false]
  apply Tape.ext
  · rfl
  funext cell
  cases cell with
  | zero => simp
  | succ j =>
    change Function.update (Tape.init (bits.map Γ.ofBool)).cells (index + 1) (Γ.ofBool bit)
      (j + 1) = (Tape.init ((bits.set index bit).map Γ.ofBool)).cells (j + 1)
    by_cases h : j < bits.length
    · rw [Tape.init_ofBool_cells_lt _ _ (by simpa),
        show (bits.set index bit)[j]'(by simpa using h) =
          (if index = j then bit else bits[j]) from List.getElem_set _]
      by_cases e : index = j
      · subst j
        simp
      · rw [Function.update_of_ne (by omega), Tape.init_ofBool_cells_lt _ _ h, ite_eq_right e]
    · have h' : (bits.set index bit).length ≤ j := by simpa using Nat.le_of_not_gt h
      rw [Function.update_of_ne (by omega), Tape.init_ofBool_cells_ge _ _ (by omega),
        Tape.init_ofBool_cells_ge _ _ h']

/-- Borrow, rewind, and halt states for the indexed reader. -/
inductive IndexedReaderControl
  | borrow | rewind | halt
  deriving DecidableEq

private instance : Fintype IndexedReaderControl where
  elems := {.borrow, .rewind, .halt}
  complete := by intro state; cases state <;> simp

private def readVerdict : Γ → Γw
  | .one => .one
  | _ => .zero

/-- Read from the parked input after advancing by the little-endian work-tape counter. -/
def indexedReaderTM : TM 1 where
  Q := IndexedReaderControl
  qstart := .borrow
  qhalt := .halt
  δ state inp work out :=
    let counter := work 0
    let action : IndexedReaderControl × Γw × Dir3 × Bool × Γw :=
      match state, counter with
      | .borrow, .zero => (.borrow, Γw.one, Dir3.right, false, TM.readBackWrite out)
      | .borrow, .one => (.rewind, Γw.zero, Dir3.left, true, TM.readBackWrite out)
      | .borrow, .blank => (.halt, Γw.blank, Dir3.stay, false, readVerdict inp)
      | .borrow, .start => (.borrow, Γw.blank, Dir3.right, false, TM.readBackWrite out)
      | .rewind, .start => (.borrow, Γw.blank, Dir3.right, false, TM.readBackWrite out)
      | .rewind, _ => (.rewind, TM.readBackWrite counter, Dir3.left, false, TM.readBackWrite out)
      | .halt, _ => (.halt, TM.readBackWrite counter, Dir3.stay, false, TM.readBackWrite out)
    let (next, w, direction, advanceInput, result) := action
    (next, fun _ => w, result, if advanceInput then Dir3.right else TM.idleDir inp,
      fun _ => if counter = Γ.start then Dir3.right else direction, TM.idleDir out)
  δ_right_of_start := by
    intro state inp work out
    cases state <;> cases h : work 0 <;>
      simp [h, TM.idleDir, Fin.forall_fin_one]

/-- The reader configuration with the designated tape heads. -/
def indexedReaderCfg (state : IndexedReaderControl) (input : Tape)
    (bits : List Bool) (position : ℕ) (output : Tape) : Cfg 1 indexedReaderTM.Q :=
  ⟨state, input, fun _ => indexedCounterTape bits position, output⟩

private theorem tape_writeBack_stay (tape : Tape) (symbol : tape.read ≠ Γ.start) :
    tape.writeAndMove (TM.readBackWrite tape.read).toΓ .stay = tape := by
  apply Tape.ext
  · simp [Tape.writeAndMove, Tape.move, Tape.write_head]
  · exact TM.tape_readBackWrite_preserves tape .stay (.inr symbol)

/-- Borrowing through a zero writes one and continues to the right. -/
theorem indexedReader_borrow_step_zero {bits : List Bool} {index : ℕ}
    (inside : index < bits.length) (bit_zero : bits[index] = false)
    {input output : Tape} (hin : input.read ≠ Γ.start) (hout : output.read ≠ Γ.start) :
    indexedReaderTM.step (indexedReaderCfg .borrow input bits (index + 1) output) =
      some (indexedReaderCfg .borrow input (bits.set index true) (index + 2) output) := by
  have hread : (indexedCounterTape bits (index + 1)).read = Γ.zero := by
    rw [indexedCounterTape_read inside, bit_zero, Γ.ofBool]
  have hwork : (indexedCounterTape bits (index + 1)).writeAndMove Γ.one .right =
      indexedCounterTape (bits.set index true) (index + 2) := by
    rw [Tape.writeAndMove, show Γ.one = Γ.ofBool true from rfl, indexedCounterTape_write inside]
    rfl
  simp [TM.step, indexedReaderTM, indexedReaderCfg, hread, TM.idleDir, hin, hout,
    Tape.move, hwork]
  simpa only [Γw.toΓ, Tape.writeAndMove, Tape.move] using tape_writeBack_stay output hout

/-- Borrowing from a one writes zero and advances the input head. -/
theorem indexedReader_borrow_step_one {bits : List Bool} {index : ℕ}
    (inside : index < bits.length) (bit_one : bits[index] = true)
    {input output : Tape} (hout : output.read ≠ Γ.start) :
    indexedReaderTM.step (indexedReaderCfg .borrow input bits (index + 1) output) =
      some (indexedReaderCfg .rewind (input.move .right) (bits.set index false) index output) := by
  have hread : (indexedCounterTape bits (index + 1)).read = Γ.one := by
    rw [indexedCounterTape_read inside, bit_one, Γ.ofBool]
  have hwork : (indexedCounterTape bits (index + 1)).writeAndMove Γ.zero .left =
      indexedCounterTape (bits.set index false) index := by
    rw [Tape.writeAndMove, show Γ.zero = Γ.ofBool false from rfl, indexedCounterTape_write inside]
    simp [Tape.move, indexedCounterTape]
  simp [TM.step, indexedReaderTM, indexedReaderCfg, hread, TM.idleDir, hout,
    hwork]
  simpa only [Γw.toΓ] using tape_writeBack_stay output hout

/-- A borrow that reaches the final blank records the addressed bit. -/
theorem indexedReader_borrow_step_blank (bits : List Bool) {input output : Tape}
    {bit : Bool} (hin : input.read = Γ.ofBool bit) (hout : output.read ≠ Γ.start) :
    indexedReaderTM.step (indexedReaderCfg .borrow input bits (bits.length + 1) output) =
      some (indexedReaderCfg .halt input bits (bits.length + 1) (output.write (Γ.ofBool bit))) := by
  have hread := indexedCounterTape_read_blank (bits := bits) (index := bits.length) le_rfl
  have hwork : (indexedCounterTape bits (bits.length + 1)).writeAndMove Γ.blank .stay =
      indexedCounterTape bits (bits.length + 1) := by
    have hn : (indexedCounterTape bits (bits.length + 1)).read ≠ Γ.start := by rw [hread]; decide
    simpa only [hread, TM.readBackWrite, Γw.toΓ] using tape_writeBack_stay _ hn
  cases bit <;> simp [TM.step, indexedReaderTM, indexedReaderCfg, hread, hin, Γ.ofBool,
    TM.idleDir, readVerdict, hout, Tape.move, Tape.writeAndMove]
  all_goals
    funext i
    simpa only [Tape.writeAndMove, Tape.move] using hwork

/-- The rewind passes one counter position without changing the tape. -/
theorem indexedReader_rewind_step_left (bits : List Bool) (position : ℕ)
    {input output : Tape} (hin : input.read ≠ Γ.start) (hout : output.read ≠ Γ.start) :
    indexedReaderTM.step (indexedReaderCfg .rewind input bits (position + 1) output) =
      some (indexedReaderCfg .rewind input bits position output) := by
  let work := indexedCounterTape bits (position + 1)
  have hn : work.read ≠ Γ.start :=
    Tape.init_ofBool_cells_ne_start bits (position + 1) (by omega)
  have hwork : work.writeAndMove (TM.readBackWrite work.read).toΓ .left =
      indexedCounterTape bits position := by
    apply Tape.ext
    · simp [work, Tape.writeAndMove, Tape.move, Tape.write_head, indexedCounterTape]
    · exact TM.tape_readBackWrite_preserves work .left (.inr hn)
  change indexedReaderTM.step ⟨.rewind, input, (fun _ => work), output⟩ = _
  simp [TM.step, indexedReaderTM, indexedReaderCfg, hn, TM.idleDir, hin, hout]
  refine ⟨rfl, ?_, ?_⟩
  · funext i
    simpa only [Γw.toΓ] using hwork
  · simpa only [Γw.toΓ] using tape_writeBack_stay output hout

/-- At the start marker the rewind restores the borrow state. -/
theorem indexedReader_rewind_step_start (bits : List Bool) {input output : Tape}
    (hin : input.read ≠ Γ.start) (hout : output.read ≠ Γ.start) :
    indexedReaderTM.step (indexedReaderCfg .rewind input bits 0 output) =
      some (indexedReaderCfg .borrow input bits 1 output) := by
  have hread : (indexedCounterTape bits 0).read = Γ.start := by
    simp [indexedCounterTape, Tape.read]
  have hwork : (indexedCounterTape bits 0).writeAndMove Γ.blank .right =
      indexedCounterTape bits 1 := rfl
  simp [TM.step, indexedReaderTM, indexedReaderCfg, hread, TM.idleDir, hin, hout, hwork]
  exact ⟨rfl, by simpa only [Γw.toΓ] using tape_writeBack_stay output hout⟩

end RelativizedClasses
