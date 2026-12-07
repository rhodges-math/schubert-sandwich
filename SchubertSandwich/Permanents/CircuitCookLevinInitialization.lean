import SchubertSandwich.Permanents.CircuitCookLevinInitialGates
import SchubertSandwich.Permanents.CircuitCookLevinInitialCode
import SchubertSandwich.Permanents.CircuitCookLevinSignalFields

/-! # The first configuration of a verifier circuit

The known prefix is compiled into constants. The free input variables are
exactly the witness bits. Initial tape cells read either a constant or one
of those bits.
-/

namespace Permanents

open Complexity Complexity.SAT Tableau

private def symbolGate (index : ℕ) : Γ → CircuitGate
  | .zero => .or ⟨false, index⟩ ⟨false, index⟩
  | .one => .or ⟨true, index⟩ ⟨true, index⟩
  | _ => .constant false

private theorem symbolGate_eval (witness : Assignment) (index : ℕ) (symbol : Γ) :
    (symbolGate index symbol).eval witness =
      decide (Γ.ofBool (witness.get index) = symbol) := by
  cases symbol <;> simp only [symbolGate, CircuitGate.eval, Lit.eval] <;>
    cases witness.get index <;> rfl

private def inputCellGate (fixedInput : List Bool) (inputs position : ℕ) (symbol : Γ) :
    CircuitGate :=
  if position = 0 then .constant (decide (Γ.start = symbol))
  else if position - 1 < fixedInput.length then
    .constant (decide (Γ.ofBool (Assignment.get fixedInput (position - 1)) = symbol))
  else
    let index := position - 1 - fixedInput.length
    if index < inputs then symbolGate index symbol else .constant (decide (Γ.blank = symbol))

private theorem inputCellGate_ordered (fixedInput : List Bool) (inputs position : ℕ) (symbol : Γ) :
    (inputCellGate fixedInput inputs position symbol).inputsLt inputs := by
  unfold inputCellGate
  split
  · trivial
  split
  · trivial
  dsimp only
  split
  · rename_i hin
    cases symbol <;> first | exact ⟨hin, hin⟩ | trivial
  · trivial

private theorem inputCellGate_eval (fixedInput witness : Assignment) {inputs : ℕ}
    (hlen : witness.length = inputs) (position : ℕ) (symbol : Γ) :
    (inputCellGate fixedInput inputs position symbol).eval witness =
      decide ((Tape.init ((fixedInput ++ witness).map Γ.ofBool)).cells position = symbol) := by
  cases position with
  | zero => simp [inputCellGate, CircuitGate.eval]
  | succ index =>
      simp only [inputCellGate, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, Tape.init,
        List.getElem?_map]
      by_cases hp : index < fixedInput.length
      · rw [ite_eq_left hp, List.getElem?_append_left hp, List.getElem?_eq_getElem hp]
        simp only [CircuitGate.eval, Assignment.get, List.getElem?_eq_getElem hp,
          Option.getD_some, Option.map_some]
      · rw [ite_eq_right hp, List.getElem?_append_right (Nat.le_of_not_gt hp)]
        by_cases hw : index - fixedInput.length < inputs
        · have hw' : index - fixedInput.length < witness.length := by rwa [hlen]
          rw [ite_eq_left hw, symbolGate_eval, List.getElem?_eq_getElem hw']
          simp only [Assignment.get, List.getElem?_eq_getElem hw', Option.getD_some,
            Option.map_some]
        · have hw' : witness.length ≤ index - fixedInput.length := by
            rw [hlen]
            exact Nat.le_of_not_gt hw
          rw [ite_eq_right hw, List.getElem?_eq_none hw']
          rfl

/-- The gate for one signal of the initial verifier configuration. -/
def circuitInitialGate (machine : NTM 1) (fixedInput : List Bool) (inputs : ℕ) :
    CircuitSignal machine.Q → CircuitGate
  | .state q => .constant (decide (machine.qstart = q))
  | .head _ position => .constant (decide (0 = position))
  | .cell tape position symbol =>
      if tape = 0 then inputCellGate fixedInput inputs position symbol
      else .constant (decide ((Tape.init []).cells position = symbol))

/-- Every initial signal gate reads only a free witness bit or a constant. -/
theorem circuitInitialGate_ordered (machine : NTM 1) (fixedInput : List Bool) (inputs : ℕ)
    (s : CircuitSignal machine.Q) :
    (circuitInitialGate machine fixedInput inputs s).inputsLt inputs := by
  cases s with
  | state => trivial
  | head => trivial
  | cell tape position symbol =>
      rw [circuitInitialGate]
      split
      · exact inputCellGate_ordered fixedInput inputs position symbol
      · trivial

/-- Gate evaluation represents precisely the initial padded verifier configuration. -/
theorem circuitInitialGate_eval (machine : NTM 1) (fixedInput witness : Assignment)
    {inputs : ℕ} (hlen : witness.length = inputs) (s : CircuitSignal machine.Q) :
    (circuitInitialGate machine fixedInput inputs s).eval witness =
      s.eval (Cfg.init machine.qstart (fixedInput ++ witness)) := by
  cases s with
  | state => rfl
  | head tape position =>
      fin_cases tape <;> rfl
  | cell tape position symbol =>
      fin_cases tape
      · exact inputCellGate_eval fixedInput witness hlen position symbol
      · rfl
      · rfl

/-- The two constants followed by the initial configuration signal gates. -/
noncomputable def circuitInitialGates (machine : NTM 1) (positions : ℕ)
    (fixedInput : List Bool) (inputs : ℕ) : List CircuitGate :=
  CircuitGate.constant true :: CircuitGate.constant false ::
    List.ofFn (fun i : Fin (circuitSignalCount machine positions) =>
      circuitInitialGate machine fixedInput inputs (circuitSignalOfIndex machine positions i))

/-- The initial gates have two constant outputs and one output per signal. -/
theorem circuitInitialGates_length (machine : NTM 1) (positions : ℕ)
    (fixedInput : List Bool) (inputs : ℕ) :
    (circuitInitialGates machine positions fixedInput inputs).length =
      circuitSignalCount machine positions + 2 := by
  simp only [circuitInitialGates, List.length_cons, List.length_ofFn]

private theorem circuitInitialGates_inputs (machine : NTM 1) (positions : ℕ)
    (fixedInput : List Bool) (inputs : ℕ) :
    ∀ g ∈ circuitInitialGates machine positions fixedInput inputs, g.inputsLt inputs := by
  intro gate hg
  simp only [circuitInitialGates, List.mem_cons, List.mem_ofFn] at hg
  rcases hg with rfl | rfl | ⟨i, rfl⟩
  · trivial
  · trivial
  · exact circuitInitialGate_ordered _ _ _ _

/-- The initial gates precede the transition layers and read only witness wires. -/
theorem circuitInitialGates_ordered (machine : NTM 1) (positions : ℕ)
    (fixedInput : List Bool) (inputs : ℕ) :
    circuitGatesInOrder inputs (circuitInitialGates machine positions fixedInput inputs) :=
  circuitGatesInOrder_of_initial (circuitInitialGates_inputs machine positions fixedInput inputs)

/-- The shared true and false wires immediately follow the witness bits. -/
theorem circuitInitialGates_constants (machine : NTM 1) (positions : ℕ)
    (fixedInput witness : Assignment) :
    let full :=
      circuitTrace witness (circuitInitialGates machine positions fixedInput witness.length)
    full.get witness.length = true ∧ full.get (witness.length + 1) = false := by
  let gates := circuitInitialGates machine positions fixedInput witness.length
  have h0 : 0 < gates.length := by rw [circuitInitialGates_length]; omega
  have h1 : 1 < gates.length := by rw [circuitInitialGates_length]; omega
  have h := circuitInitialGates_inputs machine positions fixedInput witness.length
  constructor
  · simpa only [gates, Nat.add_zero, circuitInitialGates, List.getElem_cons_zero,
      CircuitGate.eval] using
      circuitTrace_inputs_get witness gates h ⟨0, h0⟩
  · simpa only [gates, circuitInitialGates, List.getElem_cons_succ, List.getElem_cons_zero,
      CircuitGate.eval] using circuitTrace_inputs_get witness gates h ⟨1, h1⟩

/-- The output position corresponding to a configuration signal represents its initial value. -/
theorem circuitInitialGates_eval (machine : NTM 1) (positions : ℕ)
    (fixedInput witness : Assignment) (index : Fin (circuitSignalCount machine positions)) :
    (circuitTrace witness (circuitInitialGates machine positions fixedInput witness.length)).get
        (witness.length + (index.val + 2)) =
      (circuitSignalOfIndex machine positions index).eval
        (Cfg.init machine.qstart (fixedInput ++ witness)) := by
  let gates := circuitInitialGates machine positions fixedInput witness.length
  have hi : index.val + 2 < gates.length := by
    rw [circuitInitialGates_length]
    exact Nat.add_lt_add_right index.isLt 2
  have h := circuitTrace_inputs_get witness gates
    (circuitInitialGates_inputs machine positions fixedInput witness.length) ⟨index.val + 2, hi⟩
  have hgate :
      gates[index.val + 2] =
        circuitInitialGate machine fixedInput witness.length
          (circuitSignalOfIndex machine positions index) := by
    simp only [gates, circuitInitialGates, List.getElem_cons_succ, List.getElem_ofFn]
  rw [hgate] at h
  exact h.trans (circuitInitialGate_eval machine fixedInput witness rfl _)

/-- The numerical initial gate is the gate for the corresponding signal. -/
theorem circuitInitialFieldsGate_eq (machine : NTM 1) (fixedInput : Assignment)
    (inputs : ℕ) (signal : CircuitSignal machine.Q) :
    circuitInitialFieldsGate (stateIdx machine machine.qstart) fixedInput inputs
        (signal.fields machine) = circuitInitialGate machine fixedInput inputs signal := by
  cases signal with
  | state q =>
      simp [circuitInitialFieldsGate, circuitInitialReadsBit, circuitInitialValue,
        CircuitSignal.fields, circuitInitialGate, (stateIdx_inj machine).eq_iff]
  | head tape position => rfl
  | cell tape position symbol =>
      cases position with
      | zero => fin_cases tape <;> cases symbol <;> rfl
      | succ pos =>
          fin_cases tape
          · by_cases hstart : pos < fixedInput.length
            · have hn : ¬ fixedInput.length ≤ pos := Nat.not_le_of_lt hstart
              cases hbit : fixedInput.get pos <;> cases symbol <;>
                simp [circuitInitialFieldsGate, circuitInitialReadsBit, circuitInitialValue,
                  CircuitSignal.fields, circuitInitialGate, inputCellGate, hstart, hn, hbit, symIdx,
                  Γ.ofBool]
            · have hp := Nat.le_of_not_gt hstart
              by_cases hw : pos - fixedInput.length < inputs <;> cases symbol <;>
                simp [circuitInitialFieldsGate, circuitInitialReadsBit, circuitInitialValue,
                  circuitInitialBitWire, CircuitSignal.fields, circuitInitialGate,
                  inputCellGate, symbolGate, hstart, hp, hw, symIdx]
          · cases symbol <;> rfl
          · cases symbol <;> rfl

/-- Arithmetic access to the true, false, or initial signal gate. -/
def circuitInitialGateAt (states start positions : ℕ) (fixedInput : Assignment)
    (inputs index : ℕ) : CircuitGate :=
  if index = 0 then .constant true
  else if index = 1 then .constant false
  else circuitInitialFieldsGate start fixedInput inputs
    (circuitSignalFieldsAt states positions (index - 2))

/-- An initial gate's arithmetic address recovers the compiled gate. -/
theorem circuitInitialGates_get (machine : NTM 1) (positions : ℕ)
    (fixedInput : Assignment) (inputs index : ℕ)
    (hi : index < circuitSignalCount machine positions + 2) :
    (circuitInitialGates machine positions fixedInput inputs)[index]? =
      some (circuitInitialGateAt (Fintype.card machine.Q) (stateIdx machine machine.qstart)
        positions fixedInput inputs index) := by
  cases index with
  | zero => rfl
  | succ index =>
      cases index with
      | zero => rfl
      | succ index =>
          let slot : Fin (circuitSignalCount machine positions) := ⟨index, by omega⟩
          have hslot : index <
              (List.ofFn (fun i : Fin (circuitSignalCount machine positions) =>
                circuitInitialGate machine fixedInput inputs
                  (circuitSignalOfIndex machine positions i))).length := by
            rw [List.length_ofFn]
            exact slot.isLt
          simp only [circuitInitialGates, List.getElem?_cons_succ,
            List.getElem?_eq_getElem hslot, List.getElem_ofFn]
          have h := circuitInitialFieldsGate_eq machine fixedInput inputs
            (circuitSignalOfIndex machine positions slot)
          rw [circuitSignalOfIndex_fields] at h
          change some _ = some (circuitInitialFieldsGate (stateIdx machine machine.qstart)
            fixedInput inputs (circuitSignalFieldsAt (Fintype.card machine.Q) positions index))
          exact congrArg some h.symm

end Permanents
