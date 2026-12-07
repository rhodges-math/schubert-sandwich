import SchubertSandwich.RelativizedClasses.ZimandHardness
import Complexitylib.Models.TuringMachine.Hoare.SpaceFrame
import Complexitylib.Models.TuringMachine.OutputSemantics
import Complexitylib.Models.TuringMachine.Combinators.Internal.SentinelStep

/-! # Padded deterministic computation tableaux

Padded rows remain unchanged after the machine halts. A finite row records its state, all
head addresses, and writable tape symbols. Input symbols are read directly from the original
word at the recorded head address.
-/

namespace RelativizedClasses

open Complexity

private def tableauStep {k : ℕ} (machine : TM k) (cfg : Cfg k machine.Q) : Cfg k machine.Q :=
  (machine.step cfg).getD cfg

/-- A finite writable tape window containing its head, with blank cells beyond the window. -/
structure TableauTape (width : ℕ) where
  /-- The head address. -/
  head : Fin width
  /-- The symbols at addresses in the writable window. -/
  symbol : Fin width → Γ

/-- Recover a writable tape from the finite window, filling the rest with blanks. -/
def TableauTape.toTape {width : ℕ} (tape : TableauTape width) : Tape :=
  ⟨tape.head.val, fun address => if h : address < width then tape.symbol ⟨address, h⟩ else .blank⟩

/-- Finite information from a computation row, with read-only input symbols omitted. -/
structure TableauRow {k : ℕ} (machine : TM k) (width : ℕ) where
  /-- The current control state. -/
  state : machine.Q
  /-- The head address on the read-only input tape. -/
  inputHead : Fin width
  /-- The writable window of each work tape. -/
  work : Fin k → TableauTape width
  /-- The writable window of the output tape. -/
  output : TableauTape width

/-- The full configuration decoded from a row and the unchanged input word. -/
def TableauRow.toCfg {k width : ℕ} {machine : TM k} (row : TableauRow machine width)
    (input : List Bool) : Cfg k machine.Q :=
  ⟨row.state, { Tape.init (input.map Γ.ofBool) with head := row.inputHead.val },
    fun i => (row.work i).toTape, row.output.toTape⟩

/-- The expansion retains all finite tape data. -/
theorem TableauTape.toTape_injective {width : ℕ} :
    Function.Injective (TableauTape.toTape : TableauTape width → Tape) := by
  intro left right expanded
  have heads : left.head = right.head := Fin.ext (congrArg Tape.head expanded)
  have symbols : left.symbol = right.symbol := by
    funext address
    have equal := congrArg (fun tape : Tape => tape.cells address.val) expanded
    simpa only [TableauTape.toTape, dite_eq_left address.isLt] using equal
  cases left
  cases right
  simp_all

/-- Once the original input is fixed, expansion retains all finite row data. -/
theorem TableauRow.toCfg_injective {k width : ℕ} (machine : TM k) (input : List Bool) :
    Function.Injective (fun row : TableauRow machine width => row.toCfg input) := by
  intro left right expanded
  have states : left.state = right.state := congrArg Cfg.state expanded
  have heads : left.inputHead = right.inputHead :=
    Fin.ext (congrArg (fun cfg => cfg.input.head) expanded)
  have work : left.work = right.work := by
    funext i
    apply TableauTape.toTape_injective
    exact congrArg (fun cfg => cfg.work i) expanded
  have output : left.output = right.output :=
    TableauTape.toTape_injective (congrArg Cfg.output expanded)
  cases left
  cases right
  simp_all

/-- The finite window contains all head addresses and all nonblank writable cells. -/
def FitsTableauWindow {k : ℕ} {State : Type} (cfg : Cfg k State) (width : ℕ) : Prop :=
  cfg.input.head < width ∧
    (∀ i, (cfg.work i).head < width ∧ ∀ address ≥ width, (cfg.work i).cells address = Γ.blank) ∧
    cfg.output.head < width ∧ ∀ address ≥ width, cfg.output.cells address = Γ.blank

/-- Restrict the writable tapes and record the head addresses in the common window. -/
def TableauRow.ofCfg {k width : ℕ} {machine : TM k} (cfg : Cfg k machine.Q)
    (fits : FitsTableauWindow cfg width) : TableauRow machine width :=
  ⟨cfg.state, ⟨cfg.input.head, fits.1⟩,
    fun i => ⟨⟨(cfg.work i).head, (fits.2.1 i).1⟩, fun j => (cfg.work i).cells j.val⟩,
    ⟨⟨cfg.output.head, fits.2.2.1⟩, fun j => cfg.output.cells j.val⟩⟩

/-- Expanding a restricted configuration recovers it when the input tape has the original text. -/
theorem TableauRow.toCfg_ofCfg {k width : ℕ} {machine : TM k} (cfg : Cfg k machine.Q)
    (input : List Bool) (fits : FitsTableauWindow cfg width)
    (input_cells : cfg.input.cells = (Tape.init (input.map Γ.ofBool)).cells) :
    (TableauRow.ofCfg cfg fits).toCfg input = cfg := by
  apply Cfg.ext
  · rfl
  · exact Tape.ext (by rfl) input_cells.symm
  · funext i
    apply Tape.ext
    · rfl
    · funext address
      by_cases inside : address < width
      · exact dite_eq_left inside
      · exact (dite_eq_right inside).trans ((fits.2.1 i).2 address (by omega)).symm
  · apply Tape.ext
    · rfl
    · funext address
      by_cases inside : address < width
      · exact dite_eq_left inside
      · exact (dite_eq_right inside).trans (fits.2.2.2 address (by omega)).symm

/-- The local checks compare the next control state, head addresses and symbols in the window. -/
def TableauRow.Follows {k width : ℕ} {machine : TM k} (input : List Bool)
    (old new : TableauRow machine width) : Prop :=
  let next := tableauStep machine (old.toCfg input)
  new.state = next.state ∧ new.inputHead.val = next.input.head ∧
    (∀ i, (new.work i).head.val = (next.work i).head ∧
      ∀ address : Fin width, (new.work i).symbol address = (next.work i).cells address.val) ∧
    new.output.head.val = next.output.head ∧
    ∀ address : Fin width, new.output.symbol address = next.output.cells address.val

private theorem TableauTape.cells_far {width : ℕ} (tape : TableauTape width) {address : ℕ}
    (h : width ≤ address) : tape.toTape.cells address = Γ.blank :=
  dite_eq_right (Nat.not_lt.mpr h)

private theorem tableauStep_input_cells {k : ℕ} (machine : TM k) (cfg : Cfg k machine.Q) :
    (tableauStep machine cfg).input.cells = cfg.input.cells := by
  unfold tableauStep
  cases step : machine.step cfg with
  | none => rfl
  | some next => exact machine.step_input_cells step

private theorem tableauStep_work_far {k width : ℕ} {machine : TM k}
    (row : TableauRow machine width) (input : List Bool) (i : Fin k) {address : ℕ}
    (far : width ≤ address) :
    ((tableauStep machine (row.toCfg input)).work i).cells address = Γ.blank := by
  unfold tableauStep
  cases step : machine.step (row.toCfg input) with
  | none => exact (row.work i).cells_far far
  | some next =>
    have head_lt : ((row.toCfg input).work i).head < width := (row.work i).head.isLt
    rw [show (some next).getD (row.toCfg input) = next from rfl,
      machine.step_work_cells_ne step i address (by omega)]
    exact (row.work i).cells_far far

private theorem tableauStep_output_cells_ne {k : ℕ} {machine : TM k}
    (cfg : Cfg k machine.Q) {address : ℕ} (address_ne : address ≠ cfg.output.head) :
    (tableauStep machine cfg).output.cells address = cfg.output.cells address := by
  by_cases halted : cfg.state = machine.qhalt
  · simp only [tableauStep, TM.step, halted, ite_true, Option.getD_none]
  · simp only [tableauStep, TM.step, ite_eq_right halted, Option.getD_some, Tape.writeAndMove,
      Tape.move_cells, Tape.write]
    split
    · rfl
    · exact Function.update_of_ne address_ne _ _

private theorem tableauStep_output_far {k width : ℕ} {machine : TM k}
    (row : TableauRow machine width) (input : List Bool) {address : ℕ}
    (far : width ≤ address) :
    (tableauStep machine (row.toCfg input)).output.cells address = Γ.blank := by
  have head_lt : (row.toCfg input).output.head < width := row.output.head.isLt
  rw [tableauStep_output_cells_ne _ (by omega)]
  exact row.output.cells_far far

/-- Comparing the finite windows is enough to identify the whole successor configuration. -/
theorem TableauRow.toCfg_eq_of_follows {k width : ℕ} {machine : TM k}
    {input : List Bool} {old new : TableauRow machine width} (checks : old.Follows input new) :
    new.toCfg input = tableauStep machine (old.toCfg input) := by
  rcases checks with ⟨state, inputHead, work, outputHead, output⟩
  apply Cfg.ext
  · exact state
  · apply Tape.ext
    · exact inputHead
    · exact (tableauStep_input_cells machine (old.toCfg input)).symm
  · funext i
    apply Tape.ext
    · exact (work i).1
    · funext address
      by_cases inside : address < width
      · exact (dite_eq_left inside).trans ((work i).2 ⟨address, inside⟩)
      · have far := Nat.le_of_not_gt inside
        exact ((new.work i).cells_far far).trans (tableauStep_work_far old input i far).symm
  · apply Tape.ext
    · exact outputHead
    · funext address
      by_cases inside : address < width
      · exact (dite_eq_left inside).trans (output ⟨address, inside⟩)
      · have far := Nat.le_of_not_gt inside
        exact (new.output.cells_far far).trans (tableauStep_output_far old input far).symm

private theorem TableauRow.follows_of_toCfg_eq {k width : ℕ} {machine : TM k}
    {input : List Bool} {old new : TableauRow machine width}
    (exactStep : new.toCfg input = tableauStep machine (old.toCfg input)) :
    old.Follows input new := by
  unfold TableauRow.Follows
  rw [← exactStep]
  refine ⟨rfl, rfl, fun _ => ⟨rfl, fun address => ?_⟩, rfl, fun address => ?_⟩
  all_goals simp [TableauRow.toCfg, TableauTape.toTape, address.isLt]

/-- An initial row and the local checks determine the full configurations of the tableau. -/
def TableauRowsValid {k width : ℕ} {machine : TM k} (input : List Bool)
    (row : ℕ → TableauRow machine width) (timeBound : ℕ) : Prop :=
  (row 0).toCfg input = machine.initCfg input ∧
    ∀ time < timeBound, (row time).Follows input (row (time + 1))

/-- Every valid candidate row agrees with the padded deterministic computation. -/
theorem TableauRowsValid.toCfg_eq {k width timeBound : ℕ} {machine : TM k}
    {input : List Bool} {row : ℕ → TableauRow machine width}
    (valid : TableauRowsValid input row timeBound) {time : ℕ} (bounded : time ≤ timeBound) :
    (row time).toCfg input = machine.runCfg (machine.initCfg input) time := by
  induction time with
  | zero => exact valid.1
  | succ time ih =>
    rw [TableauRow.toCfg_eq_of_follows (valid.2 time (by omega)), ih (by omega)]
    rfl

/-- Reading the input never changes the symbols available in a tableau row. -/
theorem inputCells_eq_of_reaches {k : ℕ} {machine : TM k}
    {start finish : Cfg k machine.Q} (run : machine.reaches start finish) :
    finish.input.cells = start.input.cells := by
  induction run with
  | refl => rfl
  | tail _ step ih => exact (machine.step_input_cells step).trans ih

/-- Every row of a space-bounded computation fits a tape window of width
the input length plus the space budget and two end cells. -/
theorem fitsTableauWindow_of_spaceBound {k : ℕ} {machine : TM k}
    {input : List Bool} {space : ℕ}
    (bounded : ∀ c, machine.reaches (machine.initCfg input) c →
      c.WithinDecisionSpace input.length space)
    {cfg : Cfg k machine.Q} (reachable : machine.reaches (machine.initCfg input) cfg) :
    FitsTableauWindow cfg (input.length + space + 2) := by
  have hspace := bounded cfg reachable
  have headIn : cfg.input.head ≤ input.length + space + 1 := hspace.1.2
  have headOut : cfg.output.head ≤ space + 1 := hspace.2
  obtain ⟨_, run⟩ := machine.reaches_to_reachesIn reachable
  refine ⟨by omega, ?_, by omega, ?_⟩
  · intro i
    have headWork : (cfg.work i).head ≤ space := hspace.1.1 i
    refine ⟨by omega, fun address beyond => ?_⟩
    exact machine.work_cells_far_of_reachesIn space run
      (fun c hc j => (bounded c hc).1.1 j)
      (fun j pos far => by
        change (Tape.init []).cells pos = Γ.blank
        obtain ⟨index, rfl⟩ : ∃ index, pos = index + 1 := ⟨pos - 1, by omega⟩
        simp) i address (by omega)
  · intro address beyond
    clear hspace headIn headOut run
    induction reachable with
    | refl =>
      change (Tape.init []).cells address = Γ.blank
      obtain ⟨index, rfl⟩ : ∃ index, address = index + 1 := ⟨address - 1, by omega⟩
      simp
    | @tail old new incoming step ih =>
      have oldHead := (bounded old incoming).2
      have nextCfg : tableauStep machine old = new := by
        unfold tableauStep
        rw [show machine.step old = some new from step]
        rfl
      have unchanged := tableauStep_output_cells_ne old (address := address) (by omega)
      rw [nextCfg] at unchanged
      exact unchanged.trans ih

/-- The machine run supplies a valid finite-window tableau at every allowed time. -/
theorem exists_valid_tableau {k width : ℕ} {machine : TM k} {input : List Bool}
    (fits : ∀ cfg, machine.reaches (machine.initCfg input) cfg → FitsTableauWindow cfg width)
    (timeBound : ℕ) :
    ∃ rows : ℕ → TableauRow machine width, TableauRowsValid input rows timeBound := by
  have reachable (time : ℕ) :
      machine.reaches (machine.initCfg input) (machine.runCfg (machine.initCfg input) time) := by
    obtain ⟨_, _, run⟩ := machine.runCfg_reachesIn (machine.initCfg input) time
    exact TM.reaches_of_reachesIn run
  let rows (time : ℕ) :=
    TableauRow.ofCfg (machine.runCfg (machine.initCfg input) time) (fits _ (reachable time))
  have expand (time : ℕ) :
      (rows time).toCfg input = machine.runCfg (machine.initCfg input) time :=
    TableauRow.toCfg_ofCfg _ _ _ (inputCells_eq_of_reaches (reachable time))
  refine ⟨rows, expand 0, fun time _ => TableauRow.follows_of_toCfg_eq ?_⟩
  rw [expand, expand]
  rfl

end RelativizedClasses
