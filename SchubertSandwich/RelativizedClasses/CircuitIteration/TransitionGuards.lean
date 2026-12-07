import SchubertSandwich.RelativizedClasses.CircuitIteration.TransitionRows
import SchubertSandwich.RelativizedClasses.CircuitIteration.DnfCircuit

/-! # Half of each DNF term selects a unique transition row -/

namespace RelativizedClasses.CircuitIteration

open Complexity

/-- The guard has one state bit and three tests for each tape. -/
def guardLength (k : ℕ) : ℕ := 1 + 3 * (k + 2)

/-- Match the candidate state, then the heads and two read-symbol bits on every tape. -/
noncomputable def guardLiteral {k : ℕ} (M : TM k) (width row slot : ℕ) : InputBit :=
  if slot = 0 then
    .literal false (controlWire (M.stateEquiv (candidateRead M width row).1).val)
  else
    let tape := (slot - 1) / 3
    let bit := (slot - 1) % 3
    let cell := candidateHead k width row tape
    let address := cellWire (Fintype.card M.Q) width tape cell bit
    if ht : tape < k + 2 then
      if hb : bit ≠ 0 then
        .literal (!tapeSymbolBit ((candidateRead M width row).2 ⟨tape, ht⟩)
          ⟨bit - 1, by have hh : bit < 3 := Nat.mod_lt _ (by decide); omega⟩) address
      else .literal false address
    else .value false

/-- Correct control and all head/symbol coordinates are exactly the applicable read tuple. -/
def CandidateMatches {k : ℕ} (M : TM k) (width row : ℕ) (cfg : Cfg k M.Q) : Prop :=
  candidateRead M width row = configurationRead cfg ∧
    ∀ t : Fin (k + 2), candidateHead k width row t.val = (finiteTapeOf cfg t).head

/-- The window condition gives room for each numbered head. -/
theorem finiteTapeOf_head_lt {k width : ℕ} {Q : Type} {cfg : Cfg k Q}
    (hfit : FitsTableauWindow cfg width) (t : Fin (k + 2)) :
    (finiteTapeOf cfg t).head < width := by
  unfold finiteTapeOf
  split
  · exact (hfit.2.1 _).1
  · split
    · exact hfit.1
    · exact hfit.2.2.1

private theorem symbolBits_injective : Function.Injective tapeSymbolBit := by
  intro a b h
  have h0 := congrFun h (0 : Fin 2)
  have h1 := congrFun h (1 : Fin 2)
  cases a <;> cases b <;> first | rfl | contradiction

/-- Read an input literal at the port corresponding to its address. -/
theorem eval_portLiteral {k : ℕ} (M : TM k) (cfg : Cfg k M.Q) (width : ℕ)
    (sign : Bool) (port : WindowPort k (Fintype.card M.Q) width) :
    (InputBit.literal sign ((windowPortEquiv k (Fintype.card M.Q) width) port).val).eval
        (windowStateWires M cfg width) = xor (windowPortValue M cfg width port) sign := by
  let e := windowPortEquiv k (Fintype.card M.Q) width
  rw [InputBit.eval, dite_eq_left (e port).isLt]
  change xor (windowPortValue M cfg width (e.symm (e port))) sign = _
  rw [Equiv.symm_apply_apply]

private theorem eval_guard_control {k : ℕ} (M : TM k) (cfg : Cfg k M.Q) (width row : ℕ) :
    (guardLiteral M width row 0).eval (windowStateWires M cfg width) = true ↔
      (candidateRead M width row).1 = cfg.state := by
  let q := M.stateEquiv (candidateRead M width row).1
  rw [guardLiteral, ite_eq_left rfl, ← windowPortEquiv_control k (Fintype.card M.Q) width q,
    eval_portLiteral M cfg width false (.inr (.inl q))]
  simpa only [windowPortValue, Bool.xor_false, q, Equiv.apply_eq_iff_eq] using
    (decide_eq_true_iff (p := cfg.state = (candidateRead M width row).1)).trans eq_comm

private theorem cellLiteral_at_tape {k : ℕ} (M : TM k) (width row : ℕ)
    (tape : Fin (k + 2)) (bit : Fin 3) :
    guardLiteral M width row (1 + (3 * tape.val + bit.val)) =
      let cell := candidateHead k width row tape.val
      let address := cellWire (Fintype.card M.Q) width tape.val cell bit.val
      if _hb : bit.val ≠ 0 then .literal (!tapeSymbolBit ((candidateRead M width row).2 tape)
        ⟨bit.val - 1, by have := bit.isLt; omega⟩) address
      else .literal false address := by
  have hb := bit.isLt
  have hdiv : (3 * tape.val + bit.val) / 3 = tape.val := by
    rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hb, Nat.add_zero]
  simp only [guardLiteral, ite_eq_right (by omega : 1 + (3 * tape.val + bit.val) ≠ 0),
    Nat.add_sub_cancel_left, hdiv, dite_eq_left tape.isLt, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private theorem eval_guard_head {k : ℕ} (M : TM k) (cfg : Cfg k M.Q) {width row : ℕ}
    (hw : 0 < width) (t : Fin (k + 2)) :
    (guardLiteral M width row (1 + (3 * t.val + 0))).eval
        (windowStateWires M cfg width) = true ↔
      candidateHead k width row t.val = (finiteTapeOf cfg t).head := by
  let p : Fin width := ⟨candidateHead k width row t.val, Nat.mod_lt _ hw⟩
  change (guardLiteral M width row (1 + (3 * t.val + (0 : Fin 3).val))).eval
    (windowStateWires M cfg width) = true ↔ _
  rw [cellLiteral_at_tape M width row t (0 : Fin 3)]
  change (InputBit.literal false
    (cellWire (Fintype.card M.Q) width t.val p.val (0 : Fin 3).val)).eval
    (windowStateWires M cfg width) = true ↔ _
  rw [← windowPortEquiv_cell k (Fintype.card M.Q) width t p (0 : Fin 3),
    eval_portLiteral M cfg width false]
  simpa only [windowPortValue, Fin.val_zero, dite_true, Bool.xor_false, p] using
    (decide_eq_true_iff (p := (finiteTapeOf cfg t).head = candidateHead k width row t.val)).trans
      eq_comm

/-- The symbol check reads at the proposed address, before identifying it with the head. -/
theorem eval_guard_symbol {k : ℕ} (M : TM k) (cfg : Cfg k M.Q) {width row : ℕ}
    (hw : 0 < width) (t : Fin (k + 2)) (bit : Fin 2) :
    (guardLiteral M width row (1 + (3 * t.val + (bit.val + 1)))).eval
        (windowStateWires M cfg width) = true ↔
      tapeSymbolBit ((finiteTapeOf cfg t).cells (candidateHead k width row t.val)) bit =
        tapeSymbolBit ((candidateRead M width row).2 t) bit := by
  let cell : Fin width := ⟨candidateHead k width row t.val, Nat.mod_lt _ hw⟩
  let ib : Fin 3 := ⟨bit.val + 1, by have := bit.isLt; omega⟩
  change (guardLiteral M width row (1 + (3 * t.val + ib.val))).eval
      (windowStateWires M cfg width) = true ↔ _
  rw [cellLiteral_at_tape M width row t ib]
  have hib : ib.val ≠ 0 := by change bit.val + 1 ≠ 0; omega
  simp only [dite_eq_left hib, ib, Nat.add_sub_cancel]
  rw [← windowPortEquiv_cell k (Fintype.card M.Q) width t cell ib, eval_portLiteral]
  simp only [windowPortValue, dite_eq_right hib, ib, Nat.add_sub_cancel]
  cases tapeSymbolBit ((finiteTapeOf cfg t).cells (candidateHead k width row t.val)) bit <;>
    cases tapeSymbolBit ((candidateRead M width row).2 t) bit <;> decide

/-- All indexed guard literals are true exactly when the row identifies the real read tuple. -/
theorem candidateMatches_iff {k : ℕ} (M : TM k) (cfg : Cfg k M.Q) {width row : ℕ}
    (hw : 0 < width) :
    (∀ s < guardLength k, (guardLiteral M width row s).eval
        (windowStateWires M cfg width) = true) ↔ CandidateMatches M width row cfg := by
  constructor
  · intro all
    have state := (eval_guard_control M cfg width row).mp (all 0 (by unfold guardLength; omega))
    have head (t : Fin (k + 2)) :
        candidateHead k width row t.val = (finiteTapeOf cfg t).head :=
      (eval_guard_head M cfg hw t).mp (all _ (by unfold guardLength; have := t.isLt; omega))
    refine ⟨Prod.ext state (funext fun t => ?_), head⟩
    apply symbolBits_injective
    funext bit
    have equal := (eval_guard_symbol M cfg hw t bit).mp
      (all _ (by unfold guardLength; have := t.isLt; have := bit.isLt; omega))
    rw [head t] at equal
    exact equal.symm
  · rintro ⟨hread, hhead⟩ s hs
    cases s with
    | zero => exact (eval_guard_control M cfg width row).mpr (congrArg Prod.fst hread)
    | succ i =>
      let tape : Fin (k + 2) := ⟨i / 3, by unfold guardLength at hs; omega⟩
      let bit : Fin 3 := ⟨i % 3, Nat.mod_lt _ (by decide)⟩
      have hi : i + 1 = 1 + (3 * tape.val + bit.val) := by
        change i + 1 = 1 + (3 * (i / 3) + i % 3)
        rw [Nat.div_add_mod]
        omega
      rw [hi]
      rcases Nat.eq_zero_or_pos bit.val with hz | hp
      · rw [hz]
        exact (eval_guard_head M cfg hw tape).mpr (hhead tape)
      · let b : Fin 2 := ⟨bit.val - 1, by have := bit.isLt; omega⟩
        rw [show bit.val = b.val + 1 by change bit.val = bit.val - 1 + 1; omega]
        apply (eval_guard_symbol M cfg hw tape b).mpr
        rw [hhead tape, hread]
        rfl

end RelativizedClasses.CircuitIteration
