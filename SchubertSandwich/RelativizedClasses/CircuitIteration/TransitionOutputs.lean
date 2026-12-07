import SchubertSandwich.RelativizedClasses.CircuitIteration.TransitionGuards

/-! # Each selected DNF row writes a single configuration bit -/

namespace RelativizedClasses.CircuitIteration

open Complexity

/-- The control table has already chosen the relevant update in this candidate row. -/
noncomputable def candidateRule {k : ℕ} (M : TM k) (width row : ℕ) : WindowRule M :=
  windowRule M (candidateRead M width row)

/-- A written symbol bit is a constant, and an unchanged symbol bit refers to its input wire. -/
noncomputable def symbolLiteral {k : ℕ} (M : TM k) (width row : ℕ)
    (tape : Fin (k + 2)) (cell : ℕ) (bit : Fin 2) (negative : Bool) : InputBit :=
  let head := candidateHead k width row tape.val
  match (candidateRule M width row).replacement tape head cell with
  | some symbol => .value (xor (tapeSymbolBit symbol bit) negative)
  | none => .literal negative (cellWire (Fintype.card M.Q) width tape.val cell (bit.val + 1))

/-- The arithmetic output wire chooses either verdict, new control, head marker, or symbol bit.
The verdict checks both bits of the cell-one output symbol. -/
noncomputable def outputLiteral {k : ℕ} (M : TM k) (width p row b : ℕ) : InputBit :=
  let rule := candidateRule M width row
  let states := Fintype.card M.Q
  if p = 0 then
    if rule.control = M.qhalt ∧ 1 < width then
      if b = 0 then symbolLiteral M width row (outputTapeIndex k) 1 0 true
      else symbolLiteral M width row (outputTapeIndex k) 1 1 false
    else .value false
  else if b = 0 then
    if p < 1 + states then .value (decide ((M.stateEquiv rule.control).val = p - 1))
    else
      let address := p - (1 + states)
      let tape := (address / 3) / width
      let cell := (address / 3) % width
      let bit := address % 3
      if ht : tape < k + 2 then
        if hbit : bit = 0 then
          .value (decide (moveAddress (rule.move ⟨tape, ht⟩)
            (candidateHead k width row tape) = cell))
        else symbolLiteral M width row ⟨tape, ht⟩ cell
          ⟨bit - 1, by have : bit < 3 := Nat.mod_lt _ (by decide); omega⟩ false
      else .value false
  else .value true

private theorem eval_symbolLiteral {k : ℕ} (M : TM k) (cfg : Cfg k M.Q) {width row : ℕ}
    (hm : CandidateMatches M width row cfg) (t : Fin (k + 2)) (cell : Fin width)
    (bit : Fin 2) (negative : Bool) :
    (symbolLiteral M width row t cell.val bit negative).eval (windowStateWires M cfg width) =
      xor (tapeSymbolBit ((finiteTapeOf (windowAdvance M cfg) t).cells cell.val) bit) negative := by
  unfold symbolLiteral
  rw [windowAdvance_tape, performWindowRule_cells]
  have h := hm.2 t
  simp only [candidateRule, hm.1, h]
  cases (windowRule M (configurationRead cfg)).replacement t (finiteTapeOf cfg t).head cell.val
  · let b : Fin 3 := ⟨bit.val + 1, by have := bit.isLt; omega⟩
    rw [← windowPortEquiv_cell k (Fintype.card M.Q) width t cell b, eval_portLiteral]
    have hb : b.val ≠ 0 := by change bit.val + 1 ≠ 0; omega
    simp only [windowPortValue, dite_eq_right hb, b, Nat.add_sub_cancel, Option.getD_none]
  · rfl

/-- Division and remainder recover the tape, cell, and bit from its numeric address. -/
theorem cellAddress_fields (states width : ℕ) {t c b : ℕ}
    (hw : 0 < width) (hc : c < width) (hb : b < 3) :
    let a := cellWire states width t c b - (1 + states)
    (a / 3) / width = t ∧ (a / 3) % width = c ∧ a % 3 = b := by
  dsimp only [cellWire]
  rw [Nat.add_sub_cancel_left, Nat.add_comm b, Nat.mul_add_div (by decide),
    Nat.div_eq_of_lt hb, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hb,
    Nat.add_comm c, Nat.mul_add_div hw, Nat.div_eq_of_lt hc, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  exact ⟨rfl, rfl, rfl⟩

private theorem eval_output_control {k : ℕ} (M : TM k) (cfg : Cfg k M.Q) {width row : ℕ}
    (hm : CandidateMatches M width row cfg) (state : Fin (Fintype.card M.Q)) :
    ((outputLiteral M width (controlWire state.val) row 0).eval (windowStateWires M cfg width) &&
        (outputLiteral M width (controlWire state.val) row 1).eval
          (windowStateWires M cfg width)) =
      windowPortValue M (windowAdvance M cfg) width (.inr (.inl state)) := by
  have hs := state.isLt
  simp only [outputLiteral, controlWire, ite_eq_right (by omega : 1 + state.val ≠ 0),
    ite_true, ite_false, ite_eq_left (by omega : 1 + state.val < 1 + Fintype.card M.Q),
    Nat.add_sub_cancel_left, show (1 : ℕ) ≠ 0 by decide, InputBit.eval, Bool.and_true,
    windowPortValue, windowAdvance_state, candidateRule, hm.1, Fin.ext_iff]

private theorem eval_output_verdict {k : ℕ} (M : TM k) (cfg : Cfg k M.Q) {width row : ℕ}
    (hw : 1 < width) (hm : CandidateMatches M width row cfg) :
    ((outputLiteral M width 0 row 0).eval (windowStateWires M cfg width) &&
        (outputLiteral M width 0 row 1).eval (windowStateWires M cfg width)) =
      windowPortValue M (windowAdvance M cfg) width (.inl 0) := by
  by_cases hh : (candidateRule M width row).control = M.qhalt
  · have hs : M.halted (windowAdvance M cfg) := by
      change (windowAdvance M cfg).state = M.qhalt
      rw [windowAdvance_state, ← hm.1]
      exact hh
    simp only [outputLiteral, ite_true, ite_false, ite_eq_left (And.intro hh hw),
      show (1 : ℕ) ≠ 0 by decide, windowPortValue]
    have h0 := eval_symbolLiteral M cfg hm (outputTapeIndex k) ⟨1, hw⟩ 0 true
    have h1 := eval_symbolLiteral M cfg hm (outputTapeIndex k) ⟨1, hw⟩ 1 false
    rw [h0, h1, finiteTape_output]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, and_iff_right hs]
    cases (windowAdvance M cfg).output.cells 1 <;> decide
  · have hs : ¬M.halted (windowAdvance M cfg) := by
      change (windowAdvance M cfg).state ≠ M.qhalt
      rw [windowAdvance_state, ← hm.1]
      exact hh
    simp only [outputLiteral, ite_true, hh, false_and, ite_false, InputBit.eval,
      Bool.false_and, windowPortValue, hs, decide_false]

private theorem eval_output_cell {k : ℕ} (M : TM k) (cfg : Cfg k M.Q) {width row : ℕ}
    (hw : 0 < width) (hm : CandidateMatches M width row cfg) (t : Fin (k + 2))
    (cell : Fin width) (bit : Fin 3) :
    let address := cellWire (Fintype.card M.Q) width t.val cell.val bit.val
    ((outputLiteral M width address row 0).eval (windowStateWires M cfg width) &&
      (outputLiteral M width address row 1).eval (windowStateWires M cfg width)) =
        windowPortValue M (windowAdvance M cfg) width (.inr (.inr ((t, cell), bit))) := by
  let a := cellWire (Fintype.card M.Q) width t.val cell.val bit.val
  change ((outputLiteral M width a row 0).eval (windowStateWires M cfg width) &&
    (outputLiteral M width a row 1).eval (windowStateWires M cfg width)) = _
  have hpos : 1 + Fintype.card M.Q ≤ a := by unfold a cellWire; omega
  have ⟨ht, hc, hb⟩ := cellAddress_fields (Fintype.card M.Q) width (t := t.val)
    hw cell.isLt bit.isLt
  change (a - (1 + Fintype.card M.Q)) / 3 / width = t.val at ht
  change (a - (1 + Fintype.card M.Q)) / 3 % width = cell.val at hc
  change (a - (1 + Fintype.card M.Q)) % 3 = bit.val at hb
  have heval : (InputBit.value true).eval (windowStateWires M cfg width) = true := rfl
  simp only [outputLiteral, ite_eq_right (by omega : a ≠ 0), ite_true, ite_false,
    ite_eq_right (by omega : ¬ a < 1 + Fintype.card M.Q),
    show (1 : ℕ) ≠ 0 by decide, ht, hc, hb, dite_eq_left t.isLt, heval, Bool.and_true,
    windowPortValue]
  by_cases hbit : bit.val = 0
  · simp only [dite_eq_left hbit, InputBit.eval, windowAdvance_tape, performWindowRule_head,
      candidateRule, hm.1, hm.2 t]
  · simp only [dite_eq_right hbit]
    let b : Fin 2 := ⟨bit.val - 1, by have := bit.isLt; omega⟩
    change (symbolLiteral M width row t cell.val b false).eval (windowStateWires M cfg width) = _
    rw [eval_symbolLiteral M cfg hm t cell b false, Bool.xor_false]

/-- The two output literals agree with the corresponding successor bit on the matching row. -/
theorem eval_outputLiteral_pair {k : ℕ} (M : TM k) (cfg : Cfg k M.Q) {width row : ℕ}
    (hw : 1 < width) (hm : CandidateMatches M width row cfg)
    (p : Fin (windowStateWidth k (Fintype.card M.Q) width)) :
    ((outputLiteral M width p.val row 0).eval (windowStateWires M cfg width) &&
      (outputLiteral M width p.val row 1).eval (windowStateWires M cfg width)) =
        windowStateWires M (windowAdvance M cfg) width p := by
  obtain ⟨port, rfl⟩ := (windowPortEquiv k (Fintype.card M.Q) width).surjective p
  rw [windowStateWires, Equiv.symm_apply_apply]
  rcases port with verdict | state | ⟨⟨tape, cell⟩, bit⟩
  · have h : verdict = 0 := Subsingleton.elim _ _
    subst verdict
    exact eval_output_verdict M cfg hw hm
  · rw [windowPortEquiv_control]
    exact eval_output_control M cfg hm state
  · rw [windowPortEquiv_cell]
    exact eval_output_cell M cfg (by omega) hm tape cell bit

end RelativizedClasses.CircuitIteration
