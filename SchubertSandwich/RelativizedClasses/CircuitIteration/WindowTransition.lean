import SchubertSandwich.RelativizedClasses.CircuitIteration.WindowConfigurations

/-! # The transition rule selected by the bounded read tuple -/

namespace RelativizedClasses.CircuitIteration

open Complexity

/-- The input tape follows the work-tape indices. -/
def inputTapeIndex (k : ℕ) : Fin (k + 2) := ⟨k, by omega⟩

/-- The output tape is the last indexed tape. -/
def outputTapeIndex (k : ℕ) : Fin (k + 2) := ⟨k + 1, by omega⟩

/-- Embed the work tapes into the common tape numbering. -/
def workTapeIndex {k : ℕ} (i : Fin k) : Fin (k + 2) :=
  ⟨i.val, i.isLt.trans_le (Nat.le_add_right _ _)⟩

/-- The control and the symbols read from the current head positions. -/
abbrev ReadTuple {k : ℕ} (M : TM k) := M.Q × (Fin (k + 2) → Γ)

/-- All information needed to update one row once its head marks are known. -/
structure WindowRule {k : ℕ} (M : TM k) where
  /-- The next control state. -/
  control : M.Q
  /-- A replacement symbol for a writable tape; no write on the input or halted row. -/
  write : Fin (k + 2) → Option Γ
  /-- The direction of every tape head. -/
  move : Fin (k + 2) → Dir3

/-- Halted rows remain stationary. A running row follows the fixed finite transition table. -/
def windowRule {k : ℕ} (M : TM k) (read : ReadTuple M) : WindowRule M :=
  if read.1 = M.qhalt then ⟨read.1, fun _ => none, fun _ => .stay⟩
  else
    let (q, work, output, inputDir, workDir, outputDir) :=
      M.δ read.1 (read.2 (inputTapeIndex k)) (fun i => read.2 (workTapeIndex i))
        (read.2 (outputTapeIndex k))
    ⟨q,
      fun t => if h : t.val < k then some (work ⟨t.val, h⟩).toΓ
        else if t.val = k then none else some output.toΓ,
      fun t => if h : t.val < k then workDir ⟨t.val, h⟩
        else if t.val = k then inputDir else outputDir⟩

/-- The read tuple of a full configuration. -/
def configurationRead {k : ℕ} {M : TM k} (cfg : Cfg k M.Q) : ReadTuple M :=
  (cfg.state, fun i => (finiteTapeOf cfg i).read)

private theorem finiteTape_input {k : ℕ} {Q : Type} (cfg : Cfg k Q) :
    finiteTapeOf cfg (inputTapeIndex k) = cfg.input := by
  simp [finiteTapeOf, inputTapeIndex]

/-- The last tape of the finite window is the original output tape. -/
theorem finiteTape_output {k : ℕ} {Q : Type} (cfg : Cfg k Q) :
    finiteTapeOf cfg (outputTapeIndex k) = cfg.output := by
  unfold finiteTapeOf
  exact dite_eq_right (by change ¬k + 1 < k; omega) |>.trans
    (ite_eq_right (by change ¬k + 1 = k; omega))

private theorem finiteTape_work {k : ℕ} {Q : Type} (cfg : Cfg k Q) (i : Fin k) :
    finiteTapeOf cfg (workTapeIndex i) = cfg.work i := by
  unfold finiteTapeOf
  have hi : (workTapeIndex i).val < k := i.isLt
  rw [dite_eq_left hi]
  exact congrArg cfg.work (Fin.ext rfl)

/-- A total successor keeps a halted configuration unchanged. -/
def windowAdvance {k : ℕ} (M : TM k) (cfg : Cfg k M.Q) : Cfg k M.Q :=
  (M.step cfg).getD cfg

/-- The selected rule supplies the successor's control state. -/
theorem windowAdvance_state {k : ℕ} (M : TM k) (cfg : Cfg k M.Q) :
    (windowAdvance M cfg).state = (windowRule M (configurationRead cfg)).control := by
  by_cases hh : cfg.state = M.qhalt
  · simp only [windowAdvance, windowRule, TM.step, configurationRead, hh, ite_true,
      Option.getD_none]
  · simp only [windowAdvance, windowRule, TM.step, configurationRead, ite_eq_right hh,
      Option.getD_some,
      finiteTape_input, finiteTape_work, finiteTape_output]

/-- Write if applicable before moving the head. -/
def performWindowRule {k : ℕ} {M : TM k} (rule : WindowRule M) (t : Fin (k + 2))
    (old : Tape) : Tape :=
  ((rule.write t).elim old old.write).move (rule.move t)

/-- The rule updates the numbered tape in the prescribed order. -/
theorem windowAdvance_tape {k : ℕ} (M : TM k) (cfg : Cfg k M.Q) (t : Fin (k + 2)) :
    finiteTapeOf (windowAdvance M cfg) t =
      performWindowRule (windowRule M (configurationRead cfg)) t (finiteTapeOf cfg t) := by
  by_cases hh : cfg.state = M.qhalt
  · simp only [windowAdvance, windowRule, TM.step, configurationRead, hh, ite_true,
      Option.getD_none,
      performWindowRule, Option.elim, Tape.move]
  · simp only [windowAdvance, windowRule, TM.step, configurationRead, ite_eq_right hh,
      Option.getD_some,
      finiteTape_input, finiteTape_work, finiteTape_output, performWindowRule]
    by_cases hw : t.val < k
    · simp only [finiteTapeOf, dite_eq_left hw, Option.elim, Tape.writeAndMove]
    · by_cases hi : t.val = k
      · simp only [finiteTapeOf, dite_eq_right hw, ite_eq_left hi, Option.elim]
      · simp only [finiteTapeOf, dite_eq_right hw, ite_eq_right hi, Option.elim, Tape.writeAndMove]

/-- Move a head address with the tape model's saturating left convention. -/
def moveAddress (direction : Dir3) (head : ℕ) : ℕ :=
  match direction with
  | .left => head - 1
  | .right => head + 1
  | .stay => head

/-- The head update is independent of the written symbol. -/
theorem performWindowRule_head {k : ℕ} {M : TM k} (rule : WindowRule M)
    (t : Fin (k + 2)) (tape : Tape) :
    (performWindowRule rule t tape).head = moveAddress (rule.move t) tape.head := by
  unfold performWindowRule
  cases rule.move t <;> cases rule.write t <;>
    simp only [Option.elim, Tape.move, Tape.write_head, moveAddress]

/-- A replacement applies exactly at a positive marked cell. -/
def WindowRule.replacement {k : ℕ} {M : TM k} (rule : WindowRule M)
    (t : Fin (k + 2)) (head cell : ℕ) : Option Γ :=
  if cell = head ∧ head ≠ 0 then rule.write t else none

/-- Moving the head preserves cell values and a write is local to the old head. -/
theorem performWindowRule_cells {k : ℕ} {M : TM k} (rule : WindowRule M)
    (t : Fin (k + 2)) (tape : Tape) (cell : ℕ) :
    (performWindowRule rule t tape).cells cell =
      (rule.replacement t tape.head cell).getD (tape.cells cell) := by
  rw [performWindowRule, Tape.move_cells, WindowRule.replacement]
  cases rule.write t
  · split <;> rfl
  · by_cases hz : tape.head = 0
    · simp [Tape.write, hz]
    · by_cases hc : cell = tape.head
      · subst cell
        simp [Tape.write, hz]
      · simp [Tape.write, hz, hc]

/-- The one-hot verdict follows the same condition used by the original machine. -/
theorem windowStateWires_at_verdict {k : ℕ} (M : TM k) (cfg : Cfg k M.Q) (width : ℕ) :
    windowStateWires M cfg width ((windowPortEquiv k (Fintype.card M.Q) width) (.inl 0)) =
      decide (M.halted cfg ∧ cfg.output.cells 1 = Γ.one) := by
  simp only [windowStateWires, Equiv.symm_apply_apply, windowPortValue]

end RelativizedClasses.CircuitIteration
