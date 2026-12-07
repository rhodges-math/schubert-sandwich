import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RegisterDiscipline
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases

/-! # A streaming binary transform over two parked operands -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Use the right register as the scan length and extend the left register by zeros. -/
def binaryZipScan {State : Type} (step : State → Bool → Bool → State × Bool) :
    State → List Bool → List Bool → List Bool
  | _, _, [] => []
  | state, left, bit :: rest =>
    let next := step state (left[0]?.getD false) bit
    next.2 :: binaryZipScan step next.1 (left.drop 1) rest

/-- Emit exactly one result bit for every right-register digit. -/
theorem binaryZipScan_length {State : Type} (step : State → Bool → Bool → State × Bool)
    (state : State) (left right : List Bool) :
    (binaryZipScan step state left right).length = right.length := by
  induction right generalizing state left with
  | nil => rfl
  | cons b bs ih => simp only [binaryZipScan, List.length_cons, ih]

private def binarySymbol : Γ → Option Bool
  | .zero => some false
  | .one => some true
  | _ => none

private def binaryScanAction {State : Type} (step : State → Bool → Bool → State × Bool)
    (state : Option State) (left right : Γ) : Option (State × Bool) := do
  let old ← state
  let b ← binarySymbol right
  return step old ((binarySymbol left).getD false) b

/-- The two source registers are read-only and a third register receives the transformed bits. -/
def binaryRegisterScanTM {State : Type} [DecidableEq State] [Fintype State]
    (step : State → Bool → Bool → State × Bool) (initial : State) : TM 3 where
  Q := Option State
  qstart := some initial
  qhalt := none
  δ state input work output :=
    match binaryScanAction step state (work 0) (work 1) with
    | none =>
      (none, fun i => readBackWrite (work i), readBackWrite output, idleDir input,
        fun i => idleDir (work i), idleDir output)
    | some (next, bit) =>
      (some next, fun i => if i = 2 then Γw.ofBool bit else readBackWrite (work i),
        readBackWrite output, idleDir input, fun _ => .right, idleDir output)
  δ_right_of_start := by
    intro state input work output
    cases action : binaryScanAction step state (work 0) (work 1) with
    | none => simp [idleDir]
    | some result =>
      obtain ⟨mode, bit⟩ := result
      simp [idleDir]

/-- Move an encoded word's head to the indicated digit without changing its contents. -/
def binaryWordCursor (word : List Bool) (digit : ℕ) : Tape :=
  ⟨digit + 1, (registerWord word).cells⟩

/-- An in-range cursor sees its Boolean digit. -/
theorem binaryWordCursor_read {word : List Bool} {digit : ℕ} (inside : digit < word.length) :
    (binaryWordCursor word digit).read = Γ.ofBool word[digit] :=
  Tape.init_ofBool_cells_lt word digit inside

/-- A cursor at or beyond the end sees a blank. -/
theorem binaryWordCursor_blank {word : List Bool} {digit : ℕ} (outside : word.length ≤ digit) :
    (binaryWordCursor word digit).read = Γ.blank :=
  Tape.init_ofBool_cells_ge word digit outside

/-- No cursor at a digit cell reads the left-end marker. -/
theorem binaryWordCursor_not_start (word : List Bool) (digit : ℕ) :
    (binaryWordCursor word digit).read ≠ Γ.start :=
  Tape.init_ofBool_cells_ne_start word (digit + 1) (by omega)

/-- Appending a bit writes it at the first blank cell and advances the cursor. -/
theorem binaryWordCursor_write_snoc (word : List Bool) (bit : Bool) :
    (binaryWordCursor word word.length).writeAndMove (Γ.ofBool bit) .right =
      binaryWordCursor (word ++ [bit]) (word.length + 1) := by
  refine Tape.ext (by simp [Tape.writeAndMove, Tape.move, Tape.write_head, binaryWordCursor]) ?_
  funext j
  cases j with
  | zero =>
    simp [Tape.writeAndMove, Tape.move_cells, Tape.write, binaryWordCursor, registerWord]
  | succ j =>
    change ((binaryWordCursor word word.length).write (Γ.ofBool bit)).cells (j + 1) =
      (registerWord (word ++ [bit])).cells (j + 1)
    simp only [Tape.write, binaryWordCursor, Nat.succ_ne_zero, ↓reduceIte]
    by_cases same : j = word.length
    · subst j
      rw [Function.update_self]
      change Γ.ofBool bit = (binaryWordCursor (word ++ [bit]) word.length).read
      rw [binaryWordCursor_read (by simp)]
      exact congrArg Γ.ofBool (List.getElem_of_append rfl rfl).symm
    · rw [Function.update_of_ne (by omega : j + 1 ≠ word.length + 1)]
      by_cases before : j < word.length
      · change (binaryWordCursor word j).read = (binaryWordCursor (word ++ [bit]) j).read
        rw [binaryWordCursor_read before, binaryWordCursor_read (by simp; omega)]
        exact congrArg Γ.ofBool (List.getElem_append_left before).symm
      · change (binaryWordCursor word j).read = (binaryWordCursor (word ++ [bit]) j).read
        rw [binaryWordCursor_blank (by omega), binaryWordCursor_blank (by simp; omega)]

/-- Point both source heads and the write head to their next digit cells. -/
def binaryRegisterScanFrame (input output : Tape) (left right result : List Bool)
    (i j : ℕ) : MachineTapes 3 :=
  ⟨input, fun slot =>
    if slot = 0 then binaryWordCursor left i
    else if slot = 1 then binaryWordCursor right j
    else binaryWordCursor result result.length,
    output⟩

/-- Attach a scan mode to the prepared word cursors. -/
def binaryRegisterScanCfg {State : Type} [DecidableEq State] [Fintype State]
    (step : State → Bool → Bool → State × Bool) (initial : State) (mode : Option State)
    (input output : Tape) (left right result : List Bool) (i j : ℕ) :
    Cfg 3 (binaryRegisterScanTM step initial).Q :=
  (binaryRegisterScanFrame input output left right result i j).atState mode

private theorem binarySymbol_encoded (bit : Bool) : binarySymbol (Γ.ofBool bit) = some bit := by
  cases bit <;> rfl

private theorem tape_writeStay (tape : Tape) (parked : tape.read ≠ Γ.start) :
    tape.writeAndMove (readBackWrite tape.read).toΓ .stay = tape := by
  rw [Tape.writeAndMove, write_readBack tape parked]
  rfl

private theorem binaryWordCursor_readBackRight (word : List Bool) (index : ℕ) :
    (binaryWordCursor word index).writeAndMove
      (readBackWrite (binaryWordCursor word index).read).toΓ .right =
      binaryWordCursor word (index + 1) := by
  rw [Tape.writeAndMove, write_readBack _ (binaryWordCursor_not_start _ _)]
  rfl

private theorem binaryRegisterScanFrame_left (input output : Tape) (left right result : List Bool)
    (i j : ℕ) : (binaryRegisterScanFrame input output left right result i j).work 0 =
      binaryWordCursor left i := rfl

private theorem binaryRegisterScanFrame_right (input output : Tape) (left right result : List Bool)
    (i j : ℕ) : (binaryRegisterScanFrame input output left right result i j).work 1 =
      binaryWordCursor right j := rfl

private theorem binaryWordCursor_digit (word : List Bool) (digit : ℕ) :
    (binarySymbol (binaryWordCursor word digit).read).getD false =
      word[digit]?.getD false := by
  by_cases inside : digit < word.length
  · rw [binaryWordCursor_read inside, binarySymbol_encoded, List.getElem?_eq_getElem inside]
  · rw [binaryWordCursor_blank (Nat.le_of_not_lt inside),
      List.getElem?_eq_none (Nat.le_of_not_lt inside)]
    rfl

/-- For each right-hand digit the machine advances one cell and writes the prescribed result. -/
theorem binaryRegisterScan_step {State : Type} [DecidableEq State] [Fintype State]
    (step : State → Bool → Bool → State × Bool) (initial mode : State)
    {input output : Tape} (inputSafe : input.read ≠ Γ.start) (outputSafe : output.read ≠ Γ.start)
    (left : List Bool) {right : List Bool} (result : List Bool) (i : ℕ) {j : ℕ}
    (hj : j < right.length) :
    let next := step mode (left[i]?.getD false) right[j]
    (binaryRegisterScanTM step initial).step
        (binaryRegisterScanCfg step initial (some mode) input output left right result i j) =
      some (binaryRegisterScanCfg step initial (some next.1) input output left right
        (result ++ [next.2]) (i + 1) (j + 1)) := by
  let next := step mode (left[i]?.getD false) right[j]
  let first := binaryRegisterScanFrame input output left right result i j
  have active : binaryScanAction step (some mode) (first.work 0).read (first.work 1).read =
      some next := by
    rw [show first.work 0 = binaryWordCursor left i from rfl,
      show first.work 1 = binaryWordCursor right j from rfl,
      binaryWordCursor_read hj, binaryScanAction, binarySymbol_encoded]
    change some (step mode ((binarySymbol (binaryWordCursor left i).read).getD false) right[j]) =
      some next
    rw [binaryWordCursor_digit]
  dsimp only
  unfold TM.step binaryRegisterScanCfg
  change (if (some mode : Option State) = none then none else _) = _
  rw [ite_eq_right (Option.some_ne_none _)]
  dsimp only [binaryRegisterScanTM, MachineTapes.atState]
  have action : binaryScanAction step (some mode)
      ((binaryRegisterScanFrame input output left right result i j).work 0).read
      ((binaryRegisterScanFrame input output left right result i j).work 1).read = some next :=
    active
  simp only [action, Option.some.injEq]
  refine Cfg.ext rfl ?_ ?_ ?_
  · change input.move (idleDir input.read) = input
    simp [idleDir, inputSafe, Tape.move]
  · funext slot
    fin_cases slot
    · exact binaryWordCursor_readBackRight left i
    · exact binaryWordCursor_readBackRight right j
    · change (binaryWordCursor result result.length).writeAndMove (Γw.ofBool next.2).toΓ .right =
        binaryWordCursor (result ++ [next.2]) (result ++ [next.2]).length
      simpa only [Γw.ofBool_toΓ, List.length_append, List.length_singleton] using
        binaryWordCursor_write_snoc result next.2
  · exact Tape.writeAndMove_readBack_idle_of_ne_start _ outputSafe

/-- A blank on the right register ends the scan, preserving every tape. -/
theorem binaryRegisterScan_stop {State : Type} [DecidableEq State] [Fintype State]
    (step : State → Bool → Bool → State × Bool) (initial mode : State)
    {input output : Tape} (inputSafe : input.read ≠ Γ.start) (outputSafe : output.read ≠ Γ.start)
    (left right result : List Bool) (i : ℕ) {j : ℕ} (atEnd : right.length ≤ j) :
    (binaryRegisterScanTM step initial).step
        (binaryRegisterScanCfg step initial (some mode) input output left right result i j) =
      some (binaryRegisterScanCfg step initial none input output left right result i j) := by
  let first := binaryRegisterScanFrame input output left right result i j
  have stopped : binaryScanAction step (some mode) (first.work 0).read (first.work 1).read =
      none := by
    rw [show first.work 1 = binaryWordCursor right j from rfl, binaryWordCursor_blank atEnd]
    rfl
  unfold TM.step binaryRegisterScanCfg
  change (if (some mode : Option State) = none then none else _) = _
  rw [ite_eq_right (Option.some_ne_none _)]
  dsimp only [binaryRegisterScanTM, MachineTapes.atState]
  have action : binaryScanAction step (some mode)
      ((binaryRegisterScanFrame input output left right result i j).work 0).read
      ((binaryRegisterScanFrame input output left right result i j).work 1).read = none :=
    stopped
  simp only [action, Option.some.injEq]
  refine Cfg.ext rfl ?_ ?_ ?_
  · change input.move (idleDir input.read) = input
    simp [idleDir, inputSafe, Tape.move]
  · funext slot
    fin_cases slot
    · exact Tape.writeAndMove_readBack_idle_of_ne_start _ (binaryWordCursor_not_start left i)
    · exact Tape.writeAndMove_readBack_idle_of_ne_start _ (binaryWordCursor_not_start right j)
    · exact Tape.writeAndMove_readBack_idle_of_ne_start _ (binaryWordCursor_not_start result _)
  · exact Tape.writeAndMove_readBack_idle_of_ne_start _ outputSafe

/-- The remaining right digits give the exact emitted word and the number of advance steps. -/
theorem binaryRegisterScan_run {State : Type} [DecidableEq State] [Fintype State]
    (step : State → Bool → Bool → State × Bool) (initial mode : State)
    {input output : Tape} (inputSafe : input.read ≠ Γ.start) (outputSafe : output.read ≠ Γ.start)
    (left rightDone right result : List Bool) (i : ℕ) :
    let rightWord := rightDone ++ right
    (binaryRegisterScanTM step initial).reachesIn (right.length + 1)
      (binaryRegisterScanCfg step initial (some mode) input output left rightWord result
        i rightDone.length)
      (binaryRegisterScanCfg step initial none input output left rightWord
        (result ++ binaryZipScan step mode (left.drop i) right) (i + right.length)
          rightWord.length) := by
  induction right generalizing mode rightDone result i with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, Nat.add_zero, List.append_nil, binaryZipScan]
    exact .step (binaryRegisterScan_stop step initial mode inputSafe outputSafe
      left rightDone result i le_rfl) .zero
  | cons bit tail ih =>
    let next := step mode (left[i]?.getD false) bit
    have inside : rightDone.length < (rightDone ++ bit :: tail).length := by simp
    have number : (rightDone ++ bit :: tail)[rightDone.length] = bit :=
      List.getElem_of_append rfl rfl
    have one := binaryRegisterScan_step step initial mode inputSafe outputSafe
      left result i inside
    dsimp only at one
    rw [number] at one
    have more := ih next.1 (rightDone ++ [bit]) (result ++ [next.2]) (i + 1)
    dsimp only at more
    have norm : (rightDone ++ [bit]) ++ tail = rightDone ++ bit :: tail := by simp
    rw [norm] at more
    have read : (left.drop i)[0]?.getD false = left[i]?.getD false := by
      rw [List.getElem?_drop, Nat.add_zero]
    have advance : (left.drop i).drop 1 = left.drop (i + 1) := List.drop_drop
    rw [binaryZipScan, read, advance]
    simp only [List.length_cons]
    have elapsed : i + (tail.length + 1) = i + 1 + tail.length := by omega
    rw [elapsed]
    exact .step one (by simpa only [List.length_append, List.length_singleton,
      List.append_assoc, List.cons_append, List.nil_append] using more)

/-- The bound for a whole packed-operand scan is linear in the right register length. -/
theorem binaryRegisterScan_between {State : Type} [DecidableEq State] [Fintype State]
    (step : State → Bool → Bool → State × Bool) (initial : State) (input output : Tape)
    (inputSafe : Parked input) (outputSafe : Parked output) (inputLength : ℕ)
    (inputHead : input.head ≤ inputLength + 1) (outputHead : output.head = 1)
    (left right : List Bool) :
    let last := binaryRegisterScanFrame input output left right
      (binaryZipScan step initial left right) right.length right.length
    WorkspaceBetween (binaryRegisterScanTM step initial)
      (binaryRegisterScanFrame input output left right [] 0 0)
      last inputLength (right.length + 2) := by
  let machine := binaryRegisterScanTM step initial
  let first := binaryRegisterScanFrame input output left right [] 0 0
  let last := binaryRegisterScanFrame input output left right
    (binaryZipScan step initial left right) right.length right.length
  have clocked : machine.reachesIn (right.length + 1) (first.atState machine.qstart)
      (last.atState machine.qhalt) := by
    have run := binaryRegisterScan_run step initial initial inputSafe.read_ne_start
      outputSafe.read_ne_start left [] right [] 0
    dsimp only at run
    simp only [List.nil_append, List.length_nil, List.drop_zero, Nat.zero_add] at run
    exact run
  have fits : (first.atState machine.qstart).WithinDecisionSpace inputLength 1 := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i <;> exact le_rfl
    · change input.head ≤ inputLength + 1 + 1
      omega
    · change output.head ≤ 1 + 1
      omega
  exact (WorkspaceBetween.of_timed fits clocked).mono (by omega)

end RelativizedClasses
