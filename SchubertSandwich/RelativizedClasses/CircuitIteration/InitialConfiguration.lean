import SchubertSandwich.RelativizedClasses.CircuitIteration.TransitionOutputs
import SchubertSandwich.RelativizedClasses.CircuitIteration.OrbitEncoding
import Complexitylib.Classes.P.StringAccess

/-! # Read the initial bounded Turing configuration in polynomial time -/

namespace RelativizedClasses.CircuitIteration

open Complexity Encodings

/-- An initial marker or symbol bit, using the same field addresses as the model. -/
noncomputable def initialWindowBit {k : ℕ} (M : TM k) (width : ℕ)
    (input : List Bool) (index : ℕ) : Bool :=
  let states := Fintype.card M.Q
  if index = 0 then false
  else if index < 1 + states then decide ((M.stateEquiv M.qstart).val = index - 1)
  else
    let offset := index - (1 + states)
    let tape := (offset / 3) / width
    let cell := (offset / 3) % width
    let bit := offset % 3
    if bit = 0 then decide (cell = 0)
    else if cell = 0 then true
    else if tape = k ∧ cell ≤ input.length then
      if bit = 1 then false else input[cell - 1]?.getD false
    else decide (bit = 1)

private theorem initialWindowBit_mem_FP {k : ℕ} (M : TM k)
    {W I : List Bool → ℕ} {Input : List Bool → List Bool}
    (hW : UnaryFn W) (hI : UnaryFn I) (hInput : Input ∈ FP) :
    (fun x => [initialWindowBit M (W x) (Input x) (I x)]) ∈ FP := by
  let c := UnaryFn.const
  let states := 1 + Fintype.card M.Q
  have hs := FPPred.eq (c (M.stateEquiv M.qstart).val) (hI.sub (c 1))
  have hd := hI.sub (c states)
  have hbit := hd.mod (c 3)
  have hcell := (hd.div (c 3)).mod hW
  have htape := (hd.div (c 3)).div hW
  have hz := FPPred.eq hcell (c 0)
  have ho := FPPred.eq hbit (c 1)
  have hhead := FPPred.eq hbit (c 0)
  have hdata := (FPPred.eq htape (c k)).and (FPPred.le hcell (UnaryFn.length hInput))
  have hin := FPPred.ite_mem_FP ho (constFn_mem_FP [false])
    (getBit_mem_FP hInput (hcell.sub (c 1)))
  refine mem_FP_of_eq (FPPred.ite_mem_FP (FPPred.eq hI (c 0)) (constFn_mem_FP [false])
    (FPPred.ite_mem_FP (FPPred.lt hI (c states)) hs.flag_mem_FP
      (FPPred.ite_mem_FP hhead hz.flag_mem_FP
        (FPPred.ite_mem_FP hz (constFn_mem_FP [true])
          (FPPred.ite_mem_FP hdata hin ho.flag_mem_FP))))) ?_
  intro x
  simp only [initialWindowBit, states, apply_ite (fun b : Bool => [b])]

/-- The initial Boolean word is computed by reading a polynomial length vector of raw bits. -/
theorem windowStateWidth_unary {k : ℕ} (M : TM k) {W : List Bool → ℕ} (hW : UnaryFn W) :
    UnaryFn (fun x => windowStateWidth k (Fintype.card M.Q) (W x)) :=
  let c := UnaryFn.const
  (c 1).add ((c (Fintype.card M.Q)).add (((c (k + 2)).mul hW).mul (c 3)))

private theorem initialTape_eq {k : ℕ} (M : TM k) (input : List Bool) (t : Fin (k + 2)) :
    finiteTapeOf (M.initCfg input) t =
      Tape.init (if t.val = k then input.map Γ.ofBool else []) := by
  unfold finiteTapeOf
  by_cases hl : t.val < k
  · have hn : t.val ≠ k := by omega
    rw [dite_eq_left hl, ite_eq_right hn]
  · rw [dite_eq_right hl]
    by_cases he : t.val = k
    · rw [ite_eq_left he, ite_eq_left he]
    · rw [ite_eq_right he, ite_eq_right he]

private theorem initialWindowBit_cell {k : ℕ} (M : TM k) (input : List Bool) {width : ℕ}
    (tape : Fin (k + 2)) (cell : Fin width) (bit : Fin 3) :
    initialWindowBit M width input (cellWire (Fintype.card M.Q) width tape.val cell.val bit.val) =
      windowPortValue M (M.initCfg input) width (.inr (.inr ((tape, cell), bit))) := by
  let address := cellWire (Fintype.card M.Q) width tape.val cell.val bit.val
  have hw : 0 < width := Nat.zero_lt_of_lt cell.isLt
  have hlarge : 1 + Fintype.card M.Q ≤ address := by unfold address cellWire; omega
  have ⟨ht, hp, hb⟩ := cellAddress_fields (Fintype.card M.Q) width (t := tape.val)
    hw cell.isLt bit.isLt
  change (address - (1 + Fintype.card M.Q)) / 3 / width = tape.val at ht
  change (address - (1 + Fintype.card M.Q)) / 3 % width = cell.val at hp
  change (address - (1 + Fintype.card M.Q)) % 3 = bit.val at hb
  change initialWindowBit M width input address = _
  simp only [initialWindowBit, ite_eq_right (by omega : address ≠ 0),
    ite_eq_right (by omega : ¬address < 1 + Fintype.card M.Q), ht, hp, hb, windowPortValue,
    initialTape_eq]
  by_cases hbit : bit.val = 0
  · rw [ite_eq_left hbit, dite_eq_left hbit]
    change decide (cell.val = 0) = decide (0 = cell.val)
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (eq_comm.trans decide_eq_true_iff.symm))
  · rw [ite_eq_right hbit, dite_eq_right hbit]
    have hb' : bit.val = 1 ∨ bit.val = 2 := by have := bit.isLt; omega
    by_cases hc : cell.val = 0
    · rcases hb' with hb' | hb' <;> simp [hc, hb', Tape.init_cells_zero, tapeSymbolBit, Γ.encode]
    · obtain ⟨i, hi⟩ : ∃ i, cell.val = i + 1 := ⟨cell.val - 1, by omega⟩
      rw [ite_eq_right hc]
      by_cases ht' : tape.val = k
      · rw [ite_eq_left ht']
        by_cases hd : i < input.length
        · have he : tape.val = k ∧ cell.val ≤ input.length := ⟨ht', by omega⟩
          rw [ite_eq_left he, hi, Tape.init_ofBool_cells_lt input i hd, Nat.add_sub_cancel,
            List.getElem?_eq_getElem hd, Option.getD_some]
          rcases hb' with hb | hb <;> cases input[i]'hd <;>
            simp [hb, tapeSymbolBit, Γ.ofBool, Γ.encode]
        · have he : ¬(tape.val = k ∧ cell.val ≤ input.length) := by omega
          rw [ite_eq_right he, hi, Tape.init_ofBool_cells_ge input i (by omega)]
          rcases hb' with hb | hb <;> simp [hb, tapeSymbolBit, Γ.encode]
      · rw [ite_eq_right ht', ite_eq_right (fun h => ht' h.1), hi, Tape.init_nil_cells_succ]
        rcases hb' with hb | hb <;> simp [hb, tapeSymbolBit, Γ.encode]

private theorem initialWindowBit_eq {k : ℕ} (M : TM k) (input : List Bool) (width : ℕ)
    (i : Fin (windowStateWidth k (Fintype.card M.Q) width)) :
    initialWindowBit M width input i.val = windowStateWires M (M.initCfg input) width i := by
  obtain ⟨port, rfl⟩ := (windowPortEquiv k (Fintype.card M.Q) width).surjective i
  rw [windowStateWires, Equiv.symm_apply_apply]
  rcases port with verdict | state | ⟨⟨tape,cell⟩,bit⟩
  · have h : verdict = 0 := Subsingleton.elim _ _
    subst verdict
    change false = decide (M.halted (M.initCfg input) ∧ (Tape.init []).cells 1 = Γ.one)
    simp only [Tape.init_nil_cells_succ, reduceCtorEq, and_false, decide_false]
  · rw [windowPortEquiv_control]
    have hi := state.isLt
    simp only [initialWindowBit, windowPortValue, controlWire,
      ite_eq_right (by omega : 1 + state.val ≠ 0),
      ite_eq_left (by omega : 1 + state.val < 1 + Fintype.card M.Q), Nat.add_sub_cancel_left,
      Fin.ext_iff]
  · rw [windowPortEquiv_cell]
    exact initialWindowBit_cell M input tape cell bit

/-- The canonical initial bounded configuration is polynomial-time writable. -/
theorem windowInitialBits_mem_FP {k : ℕ} (M : TM k) {W : List Bool → ℕ}
    {Input : List Bool → List Bool} (hW : UnaryFn W) (hInput : Input ∈ FP) :
    (fun x => windowStateBits M (M.initCfg (Input x)) (W x)) ∈ FP := by
  have hw := windowStateWidth_unary M hW
  refine mem_FP_of_eq (bitwise_mem_FP
    (b := fun x i => initialWindowBit M (W x) (Input x) i) hw.mem_FP
    (initialWindowBit_mem_FP M (hW.comp pairFst_mem_FP) UnaryFn.index
      (mem_FP_comp pairFst_mem_FP hInput)) ?_) ?_
  · intro x i
    simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]
  · intro x
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, windowStateBits_length]
    · intro i hi hj
      rw [List.getElem_map, List.getElem_range]
      change i < (List.ofFn (windowStateWires M (M.initCfg (Input x)) (W x))).length at hj
      change initialWindowBit M (W x) (Input x) i =
        (List.ofFn (windowStateWires M (M.initCfg (Input x)) (W x)))[i]'hj
      rw [List.getElem_ofFn]
      exact initialWindowBit_eq M (Input x) (W x) ⟨i, by
        simpa only [List.length_map, List.length_range] using hi⟩

end RelativizedClasses.CircuitIteration
