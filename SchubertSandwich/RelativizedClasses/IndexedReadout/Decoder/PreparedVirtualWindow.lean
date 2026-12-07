import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.VirtualSymbolStep

/-! # Preparing a bounded state word for one virtual input symbol -/

namespace RelativizedClasses

open Complexity CircuitIteration Encodings

/-- The encoded tape with the simulated symbol under the head at position one. -/
def singleSymbolTapeBit (symbol : List Bool) (cell bit : ℕ) : Bool :=
  if bit = 0 then decide (cell = 1)
  else if cell = 1 then symbol[bit - 1]?.getD false
  else if cell = 0 then true else decide (bit = 1)

/-- Replace exactly the input tape's block before a machine transition. -/
def preparedVirtualWindowBit (k states width : ℕ) (symbol prior : List Bool) (index : ℕ) : Bool :=
  let offset := index - (1 + states)
  if 1 + states ≤ index ∧ offset / 3 / width = k then
    singleSymbolTapeBit symbol (offset / 3 % width) (offset % 3)
  else prior[index]?.getD false

/-- The prepared state word has the same layout and width as a bounded transition. -/
def preparedVirtualWindow (k states width : ℕ) (symbol prior : List Bool) : List Bool :=
  (List.range (windowStateWidth k states width)).map
    (preparedVirtualWindowBit k states width symbol prior)

private theorem singleSymbolTapeBit_mem_FP {S : List Bool → List Bool}
    {C B : List Bool → ℕ} (hs : S ∈ FP) (hc : UnaryFn C) (hb : UnaryFn B) :
    (fun z => [singleSymbolTapeBit (S z) (C z) (B z)]) ∈ FP := by
  let c := UnaryFn.const
  refine mem_FP_of_eq (FPPred.ite_mem_FP (FPPred.eq hb (c 0))
    (FPPred.eq hc (c 1)).flag_mem_FP
    (FPPred.ite_mem_FP (FPPred.eq hc (c 1)) (getBit_mem_FP hs (hb.sub (c 1)))
      (FPPred.ite_mem_FP (FPPred.eq hc (c 0)) (constFn_mem_FP [true])
        (FPPred.eq hb (c 1)).flag_mem_FP))) fun z => ?_
  simp only [singleSymbolTapeBit, apply_ite (fun b : Bool => [b])]

private theorem preparedVirtualWindowBit_mem_FP (k states : ℕ) {W I : List Bool → ℕ}
    {S P : List Bool → List Bool} (hw : UnaryFn W) (hi : UnaryFn I)
    (hs : S ∈ FP) (hp : P ∈ FP) :
    (fun z => [preparedVirtualWindowBit k states (W z) (S z) (P z) (I z)]) ∈ FP := by
  let c := UnaryFn.const
  have hOffset := hi.sub (c (1 + states))
  have hCell := (hOffset.div (c 3)).mod hw
  have hBit := hOffset.mod (c 3)
  have hTape := (hOffset.div (c 3)).div hw
  have h := (FPPred.le (c (1 + states)) hi).and (FPPred.eq hTape (c k))
  refine mem_FP_of_eq (FPPred.ite_mem_FP h (singleSymbolTapeBit_mem_FP hs hCell hBit)
    (getBit_mem_FP hp hi)) fun z => ?_
  simp only [preparedVirtualWindowBit, apply_ite (fun b : Bool => [b])]

/-- Preparing the next input field takes polynomial time in the compact state and its width. -/
theorem preparedVirtualWindow_mem_FP {k : ℕ} (M : TM k) {W : List Bool → ℕ}
    {S P : List Bool → List Bool} (hw : UnaryFn W) (hs : S ∈ FP) (hp : P ∈ FP) :
    (fun z => preparedVirtualWindow k (Fintype.card M.Q) (W z) (S z) (P z)) ∈ FP := by
  refine bitwise_mem_FP (windowStateWidth_unary M hw).mem_FP
    (preparedVirtualWindowBit_mem_FP k (Fintype.card M.Q) (hw.comp pairFst_mem_FP)
      UnaryFn.index (mem_FP_comp pairFst_mem_FP hs) (mem_FP_comp pairFst_mem_FP hp)) ?_
  intro z i
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- An address in the bounded word reads its labelled configuration bit. -/
theorem windowStateBits_lookup {k : ℕ} (M : TM k) (cfg : Cfg k M.Q) (width : ℕ)
    (i : Fin (windowStateWidth k (Fintype.card M.Q) width)) :
    (windowStateBits M cfg width)[i.val]?.getD false = windowStateWires M cfg width i := by
  simp only [windowStateBits, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]

private theorem prepareVirtual_cell {k : ℕ} (M : TM k) {width : ℕ} (cfg : VirtualInputCfg k M.Q)
    (old : Tape) (symbol : Γ) (tape : Fin (k + 2)) (cell : Fin width) (bit : Fin 3) :
    let port := (windowPortEquiv k (Fintype.card M.Q) width) (.inr (.inr ((tape, cell), bit)))
    preparedVirtualWindowBit k (Fintype.card M.Q) width symbol.encode
        (windowStateBits M (cfg.withInputTape old) width) port.val =
      windowPortValue M (cfg.withSymbol symbol) width (.inr (.inr ((tape, cell), bit))) := by
  dsimp only
  let port := (windowPortEquiv k (Fintype.card M.Q) width) (.inr (.inr ((tape, cell), bit)))
  have hp : port.val = cellWire (Fintype.card M.Q) width tape.val cell.val bit.val :=
    windowPortEquiv_cell _ _ _ _ _ _
  have ⟨ht, hc, hb⟩ := cellAddress_fields (Fintype.card M.Q) width (t := tape.val)
    (Nat.zero_lt_of_lt cell.isLt) cell.isLt bit.isLt
  rw [← hp] at ht hc hb
  have hlarge : 1 + Fintype.card M.Q ≤ port.val := by rw [hp]; unfold cellWire; omega
  change preparedVirtualWindowBit k (Fintype.card M.Q) width symbol.encode
      (windowStateBits M (cfg.withInputTape old) width) port.val = _
  simp only [preparedVirtualWindowBit, hlarge, ht, hc, hb, true_and]
  by_cases htape : tape.val = k
  · rw [ite_eq_left htape]
    have hn : ¬tape.val < k := by omega
    simp only [windowPortValue, finiteTapeOf, dite_eq_right hn, ite_eq_left htape,
      VirtualInputCfg.withSymbol, VirtualInputCfg.withInputTape, singleSymbolTape]
    by_cases hbit : bit.val = 0
    · simp [singleSymbolTapeBit, hbit, eq_comm]
    · simp only [singleSymbolTapeBit, ite_eq_right hbit, dite_eq_right hbit]
      by_cases hcell : cell.val = 1
      · simp [hcell, tapeSymbolBit]
      · rw [ite_eq_right hcell, ite_eq_right hcell]
        have hcases : bit.val = 1 ∨ bit.val = 2 := by have := bit.isLt; omega
        by_cases hzero : cell.val = 0 <;>
          rcases hcases with hbit | hbit <;>
            simp [hzero, hbit, tapeSymbolBit, Γ.encode]
  · rw [ite_eq_right htape, windowStateBits_lookup, windowStateWires, Equiv.symm_apply_apply]
    simp only [windowPortValue, finiteTapeOf, ite_eq_right htape, VirtualInputCfg.withSymbol,
      VirtualInputCfg.withInputTape]

/-- The packed replacement agrees bit-for-bit with the configuration's single-symbol tape. -/
theorem preparedVirtualWindow_spec {k : ℕ} (M : TM k) (width : ℕ)
    (cfg : VirtualInputCfg k M.Q) (old : Tape) (symbol : Γ) :
    preparedVirtualWindow k (Fintype.card M.Q) width symbol.encode
      (windowStateBits M (cfg.withInputTape old) width) =
        windowStateBits M (cfg.withSymbol symbol) width := by
  apply List.ext_getElem
  · simp [preparedVirtualWindow, windowStateBits_length]
  · intro i hi hright
    simp only [preparedVirtualWindow, List.length_map, List.length_range] at hi
    simp only [preparedVirtualWindow, List.getElem_map, List.getElem_range,
      windowStateBits, List.getElem_ofFn]
    let j : Fin (windowStateWidth k (Fintype.card M.Q) width) := ⟨i, hi⟩
    change preparedVirtualWindowBit k (Fintype.card M.Q) width symbol.encode
        (windowStateBits M (cfg.withInputTape old) width) j.val =
      windowStateWires M (cfg.withSymbol symbol) width j
    obtain ⟨port, hp⟩ := (windowPortEquiv k (Fintype.card M.Q) width).surjective j
    rw [← hp, windowStateWires, Equiv.symm_apply_apply]
    rcases port with verdict | state | ⟨⟨tape, cell⟩, bit⟩
    · have he : verdict = 0 := Subsingleton.elim _ _
      subst verdict
      have hn : ¬1 + Fintype.card M.Q ≤
          ((windowPortEquiv k (Fintype.card M.Q) width) (.inl 0)).val := by
        change ¬1 + Fintype.card M.Q ≤ 0
        omega
      simp only [preparedVirtualWindowBit, hn, false_and, ite_false, windowStateBits_lookup,
        windowStateWires, Equiv.symm_apply_apply]
      rfl
    · have hn : ¬1 + Fintype.card M.Q ≤
          ((windowPortEquiv k (Fintype.card M.Q) width) (.inr (.inl state))).val := by
        rw [windowPortEquiv_control, controlWire]
        exact fun h => (Nat.not_le_of_lt state.isLt) (Nat.le_of_add_le_add_left h)
      simp only [preparedVirtualWindowBit, hn, false_and, ite_false, windowStateBits_lookup,
        windowStateWires, Equiv.symm_apply_apply]
      rfl
    · exact prepareVirtual_cell M cfg old symbol tape cell bit

end RelativizedClasses
