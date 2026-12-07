import SchubertSandwich.Permanents.CircuitCookLevinSignals

/-! # Arithmetic signal fields

The fields describe a state, head or cell using natural numbers for the
emitter. For a state, the position field holds its control-state index.
-/

namespace Permanents

open Complexity Complexity.SAT Tableau

/-- Decode a layer index into its numerical signal fields. -/
def circuitSignalFieldsAt (states width index : ℕ) : CircuitSignalFields :=
  if index < states then ⟨0, 0, index, 0⟩
  else if index < states + 3 * width then
    let offset := index - states
    ⟨1, offset / width, offset % width, 0⟩
  else
    let offset := index - states - 3 * width
    let withinTape := offset % (width * 4)
    ⟨2, offset / (width * 4), withinTape / 4, withinTape % 4⟩

/-- Encode a signal's numerical fields as its index in a layer. -/
def CircuitSignalFields.index (states width : ℕ) (fields : CircuitSignalFields) : ℕ :=
  if fields.kind = 0 then fields.position
  else if fields.kind = 1 then states + (fields.position + width * fields.tape)
  else states + (3 * width +
    (fields.symbol + 4 * fields.position + (width * 4) * fields.tape))

/-- Numerical encoding agrees with the finite signal index. -/
theorem CircuitSignal.fields_index (machine : NTM 1) (width : ℕ)
    (signal : CircuitSignal machine.Q) (hs : signal.inWindow width) :
    (signal.fields machine).index (Fintype.card machine.Q) width =
      circuitSignalIndex machine width signal := by
  cases signal with
  | state q => exact (circuitSignalIndex_state machine width q).symm
  | head tape position => exact (circuitSignalIndex_head machine width tape position hs).symm
  | cell tape position symbol =>
      exact (circuitSignalIndex_cell machine width tape position symbol hs).symm

/-- Numerical decoding agrees with the finite signal decoder. -/
theorem circuitSignalOfIndex_fields (machine : NTM 1) (width : ℕ)
    (index : Fin (circuitSignalCount machine width)) :
    (circuitSignalOfIndex machine width index).fields machine =
      circuitSignalFieldsAt (Fintype.card machine.Q) width index.val := by
  by_cases hs : index.val < Fintype.card machine.Q
  · rw [circuitSignalOfIndex_state machine width index hs, circuitSignalFieldsAt, ite_eq_left hs]
    have h := (Fintype.equivFin machine.Q).apply_symm_apply ⟨index.val, hs⟩
    simp only [CircuitSignal.fields, stateIdx, h]
  · by_cases hh : index.val < Fintype.card machine.Q + 3 * width
    · obtain ⟨tape, position, h, htape, hposition⟩ :=
        circuitSignalOfIndex_head machine width index (Nat.le_of_not_gt hs) hh
      rw [h, circuitSignalFieldsAt, ite_eq_right hs, ite_eq_left hh]
      simp only [CircuitSignal.fields, htape, hposition]
    · obtain ⟨tape, position, symbol, h, htape, hposition, hsymbol⟩ :=
        circuitSignalOfIndex_cell machine width index (Nat.le_of_not_gt hh)
      rw [h, circuitSignalFieldsAt, ite_eq_right hs, ite_eq_right hh]
      have hs' : symIdx (circuitSymbolOfIndex symbol) = symbol.val := by
        fin_cases symbol <;> rfl
      simp only [CircuitSignal.fields, htape, hposition, hs', hsymbol]

end Permanents
