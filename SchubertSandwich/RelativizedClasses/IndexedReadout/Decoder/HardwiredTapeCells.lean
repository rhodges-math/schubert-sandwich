import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.OracleParallelRepeat
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.OutputTableauOrbit
import Mathlib.Data.List.OfFn

/-! # Hardwire the fixed input fields into the initial Turing row -/

namespace RelativizedClasses

open Complexity CircuitIteration

/-- A variable input symbol occupies this cell of a fixed prefix followed by the input bits. -/
def variableInputCell (fixedLength arity address : ℕ) : Option (Fin arity) :=
  if h : fixedLength < address ∧ address ≤ fixedLength + arity then
    some ⟨address - fixedLength - 1, by omega⟩
  else none

/-- A variable cell reads its indexed input. Every other cell is independent of the free bits. -/
theorem variableInputCell_spec {arity : ℕ} (fixed : List Bool) (input : Fin arity → Bool)
    (address : ℕ) :
    (Tape.init ((fixed ++ List.ofFn input).map Γ.ofBool)).cells address =
      match variableInputCell fixed.length arity address with
      | some i => Γ.ofBool (input i)
      | none => (Tape.init ((fixed ++ List.replicate arity false).map Γ.ofBool)).cells address := by
  cases address with
  | zero => simp [variableInputCell]
  | succ i =>
    by_cases ha : i < fixed.length
    · have hn : ¬(fixed.length < i + 1 ∧ i + 1 ≤ fixed.length + arity) := by omega
      have hf : i < (fixed ++ List.ofFn input).length := by simp; omega
      have hh : i < (fixed ++ List.replicate arity false).length := by simp; omega
      rw [variableInputCell, dite_eq_right hn, Tape.init_ofBool_cells_lt _ _ hf,
        Tape.init_ofBool_cells_lt _ _ hh, List.getElem_append_left ha, List.getElem_append_left ha]
    · by_cases hb : i < fixed.length + arity
      · have hn : fixed.length < i + 1 ∧ i + 1 ≤ fixed.length + arity := by omega
        have hf : i < (fixed ++ List.ofFn input).length := by simpa
        rw [variableInputCell, dite_eq_left hn, Tape.init_ofBool_cells_lt _ _ hf,
          List.getElem_append_right (by omega), List.getElem_ofFn]
        congr 2
        apply Fin.ext
        change i - fixed.length = i + 1 - fixed.length - 1
        omega
      · have hn : ¬(fixed.length < i + 1 ∧ i + 1 ≤ fixed.length + arity) := by omega
        have hf : (fixed ++ List.ofFn input).length ≤ i := by simpa using Nat.le_of_not_gt hb
        have hh : (fixed ++ List.replicate arity false).length ≤ i := by
          simpa using Nat.le_of_not_gt hb
        rw [variableInputCell, dite_eq_right hn, Tape.init_ofBool_cells_ge _ _ hf,
          Tape.init_ofBool_cells_ge _ _ hh]

/-- Only the value bit of an input-tape symbol can depend on the free address. -/
def variableWindowPort {k states width : ℕ} (fixedLength arity : ℕ) :
    WindowPort k states width → Option (Fin arity)
  | .inr (.inr ((tape, cell), bit)) =>
    if tape.val = k ∧ bit.val = 2 then variableInputCell fixedLength arity cell.val else none
  | _ => none

private theorem tapeSymbolBit_ofBool (value : Bool) (bit : Fin 2) :
    tapeSymbolBit (Γ.ofBool value) bit = if bit.val = 0 then false else value := by
  fin_cases bit <;> cases value <;> rfl

/-- The free inputs and constants reproduce the exact initial row. -/
theorem variableWindowPort_spec {k width arity : ℕ} (M : TM k) (fixed : List Bool)
    (input : Fin arity → Bool) (port : WindowPort k (Fintype.card M.Q) width) :
    windowPortValue M (M.initCfg (fixed ++ List.ofFn input)) width port =
      match variableWindowPort fixed.length arity port with
      | some i => input i
      | none => windowPortValue M (M.initCfg (fixed ++ List.replicate arity false)) width port := by
  rcases port with verdict | state | ⟨⟨tape, cell⟩, bit⟩
  · rfl
  · rfl
  by_cases hw : tape.val < k
  · have hne : tape.val ≠ k := hw.ne
    simp only [variableWindowPort, hne, false_and, ite_false]
    simp only [windowPortValue, finiteTapeOf, dite_eq_left hw]
  by_cases ht : tape.val = k
  · by_cases hh : bit.val = 0
    · simp only [variableWindowPort, ht, true_and, hh, show (0 : ℕ) ≠ 2 by decide, ite_false]
      unfold windowPortValue finiteTapeOf
      simp only [dite_eq_right hw, ite_eq_left ht, dite_eq_left hh]
      rfl
    · have h0 : 0 < bit.val := Nat.pos_of_ne_zero hh
      have h3 := bit.isLt
      unfold windowPortValue finiteTapeOf
      simp only [dite_eq_right hw, ite_eq_left ht, dite_eq_right hh]
      have hc := variableInputCell_spec fixed input cell.val
      change (Tape.init ((fixed ++ List.ofFn input).map Γ.ofBool)).cells cell.val = _ at hc
      change tapeSymbolBit _ _ = _
      rw [show (M.initCfg (fixed ++ List.ofFn input)).input.cells cell.val = _ from hc]
      simp only [variableWindowPort, ht, true_and]
      cases he : variableInputCell fixed.length arity cell.val with
      | none => simp only [ite_self]
      | some i =>
        rw [tapeSymbolBit_ofBool]
        by_cases hb : bit.val = 2
        · simp [hb]
        · have h1 : bit.val = 1 := by omega
          simp only [h1, Nat.reduceSub, ite_true]
          have hbcell : variableInputCell fixed.length arity cell.val = some i := he
          unfold variableInputCell at hbcell
          split at hbcell
          · rename_i hfield
            have hgt : 0 < cell.val := by omega
            have hlt : cell.val - 1 < (fixed ++ List.replicate arity false).length := by simp; omega
            have hpos : cell.val = cell.val - 1 + 1 := by omega
            have hsym := Tape.init_ofBool_cells_lt (fixed ++ List.replicate arity false)
              (cell.val - 1) hlt
            have hcell := (congrArg (fun j => (Tape.init
              ((fixed ++ List.replicate arity false).map Γ.ofBool)).cells j) hpos).trans hsym
            change false = tapeSymbolBit ((Tape.init
              ((fixed ++ List.replicate arity false).map Γ.ofBool)).cells cell.val) _
            rw [hcell, tapeSymbolBit_ofBool]
            rfl
          · cases hbcell
  · simp only [variableWindowPort, ht, false_and, ite_false]
    unfold windowPortValue finiteTapeOf
    simp only [dite_eq_right hw, ite_eq_right ht]

end RelativizedClasses

