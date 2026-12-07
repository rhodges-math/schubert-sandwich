import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.OraclePrefixMux

/-! # Selecting the exact length of the reduction's query word -/

namespace RelativizedClasses

open Complexity
open scoped Classical

/-- The original payload or length-flag bit sits at an initial circuit gate. -/
def oraclePrefixInputGate (width : ℕ) (i : Fin (oraclePrefixWidth width)) :
    Fin (oraclePrefixGates width) :=
  ⟨i.val, i.isLt.trans_le (by unfold oraclePrefixGates; omega)⟩

/-- The accumulator starts with a zero gate at the end of the input ports. -/
def oraclePrefixStartGate (width : ℕ) : Fin (oraclePrefixGates width) :=
  ⟨oraclePrefixWidth width, by unfold oraclePrefixGates; omega⟩

/-- Each length has an oracle query, its masked value and the accumulated disjunction. -/
def oraclePrefixPhaseGate (width : ℕ) (j : Fin (width + 1)) (op : Fin 3) :
    Fin (oraclePrefixGates width) :=
  ⟨oraclePrefixWidth width + 1 + 3 * j.val + op.val, by
    have hj := j.isLt
    have ho := op.isLt
    unfold oraclePrefixGates
    omega⟩

/-- The computed prefix of the computed fixed-width payload. -/
def oraclePrefixPayload (width : ℕ) (input : Fin (oraclePrefixWidth width) → Bool)
    (j : Fin (width + 1)) : List Bool :=
  List.ofFn fun i : Fin j.val => input
    ⟨i.val, by have hi := i.isLt; have hj := j.isLt; unfold oraclePrefixWidth; omega⟩

/-- The flag denoting that the reduction output has the given length. -/
def oraclePrefixFlag (width : ℕ) (input : Fin (oraclePrefixWidth width) → Bool)
    (j : Fin (width + 1)) : Bool :=
  input ⟨width + j.val, by have hj := j.isLt; unfold oraclePrefixWidth; omega⟩

private theorem oraclePrefixGate_inputCase (width : ℕ) (gate : Fin (oraclePrefixGates width))
    (h : gate.val < oraclePrefixWidth width) :
    oraclePrefixGate width gate = .input ⟨gate.val, h⟩ := by
  unfold oraclePrefixGate
  dsimp only
  rw [dite_eq_left h]

private theorem oraclePrefixGate_startCase (width : ℕ) (gate : Fin (oraclePrefixGates width))
    (h : gate.val = oraclePrefixWidth width) :
    oraclePrefixGate width gate = .constant false := by
  have hn : ¬gate.val < oraclePrefixWidth width := by omega
  unfold oraclePrefixGate
  dsimp only
  rw [dite_eq_right hn, dite_eq_left h]

/-- An original bit is computed by its input gate. -/
theorem oraclePrefixMux_input (width : ℕ) (Q : Language) (input : Fin (oraclePrefixWidth
    width) → Bool)
    (i : Fin (oraclePrefixWidth width)) :
    (oraclePrefixMux width).evalGate Q input (oraclePrefixInputGate width i) = input i := by
  have hg : (oraclePrefixMux width).gate (oraclePrefixInputGate width i) = .input i :=
    oraclePrefixGate_inputCase width (oraclePrefixInputGate width i) i.isLt
  rw [OracleCircuit.evalGate.eq_def, hg]

/-- The accumulator before the first query is false. -/
theorem oraclePrefixMux_start (width : ℕ) (Q : Language)
    (input : Fin (oraclePrefixWidth width) → Bool) :
    (oraclePrefixMux width).evalGate Q input (oraclePrefixStartGate width) = false := by
  have hg : (oraclePrefixMux width).gate (oraclePrefixStartGate width) = .constant false :=
    oraclePrefixGate_startCase width (oraclePrefixStartGate width) rfl
  rw [OracleCircuit.evalGate.eq_def, hg]

private theorem phase_offset (width : ℕ) (j : Fin (width + 1)) (op : Fin 3) :
    (oraclePrefixPhaseGate width j op).val - oraclePrefixWidth width - 1 = 3 * j.val + op.val := by
  simp only [oraclePrefixPhaseGate, Fin.val_mk]
  omega

private theorem phase_above (width : ℕ) (j : Fin (width + 1)) (op : Fin 3) :
    oraclePrefixWidth width < (oraclePrefixPhaseGate width j op).val := by
  simp only [oraclePrefixPhaseGate, Fin.val_mk]
  omega

private theorem phase_div_mod (width : ℕ) (j : Fin (width + 1)) (op : Fin 3) :
    let off := (oraclePrefixPhaseGate width j op).val - oraclePrefixWidth width - 1
    off / 3 = j.val ∧ off % 3 = op.val := by
  dsimp only
  rw [phase_offset, Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt op.isLt, Nat.add_zero,
    Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt op.isLt]
  exact ⟨rfl, rfl⟩

/-- The first gate for a length asks Q on exactly that prefix. -/
theorem oraclePrefixMux_query (width : ℕ) (Q : Language)
    (input : Fin (oraclePrefixWidth width) → Bool) (j : Fin (width + 1)) :
    (oraclePrefixMux width).evalGate Q input (oraclePrefixPhaseGate width j 0) =
      decide (oraclePrefixPayload width input j ∈ Q) := by
  classical
  let gateIndex := oraclePrefixPhaseGate width j 0
  have above := phase_above width j 0
  obtain ⟨hdiv, hmod⟩ := phase_div_mod width j 0
  have hg : (oraclePrefixMux width).gate gateIndex =
      .query (List.ofFn fun i : Fin j.val => ⟨i.val, by
        have hj := j.isLt
        have hi := i.isLt
        unfold oraclePrefixWidth at above
        omega⟩) := by
    simp only [oraclePrefixMux, oraclePrefixGate, gateIndex,
      dite_eq_right (by omega : ¬(oraclePrefixPhaseGate width j 0).val < oraclePrefixWidth width),
      dite_eq_right (by omega : (oraclePrefixPhaseGate width j 0).val ≠ oraclePrefixWidth width),
      hmod, hdiv, dite_eq_left, Fin.val_zero, Fin.val_cast]
  change (oraclePrefixMux width).evalGate Q input gateIndex = _
  rw [OracleCircuit.evalGate.eq_def, hg]
  simp only [List.map_ofFn]
  congr 1
  unfold oraclePrefixPayload
  congr 1
  apply congrArg (List.ofFn (n := j.val))
  funext i
  exact oraclePrefixMux_input width Q input ⟨i.val, by
    have hj := j.isLt
    have hi := i.isLt
    unfold oraclePrefixWidth
    omega⟩

/-- The second gate combines the query with the selected output length. -/
theorem oraclePrefixMux_mask (width : ℕ) (Q : Language)
    (input : Fin (oraclePrefixWidth width) → Bool) (j : Fin (width + 1)) :
    (oraclePrefixMux width).evalGate Q input (oraclePrefixPhaseGate width j 1) =
      (decide (oraclePrefixPayload width input j ∈ Q) && oraclePrefixFlag width input j) := by
  classical
  let gateIndex := oraclePrefixPhaseGate width j 1
  have above := phase_above width j 1
  obtain ⟨hdiv, hmod⟩ := phase_div_mod width j 1
  have hg : (oraclePrefixMux width).gate gateIndex =
      .conj ⟨(oraclePrefixPhaseGate width j 0).val, by
        simp only [gateIndex, oraclePrefixPhaseGate]; omega⟩
        ⟨width + j.val, by
          have hj := j.isLt
          unfold oraclePrefixWidth at above
          omega⟩ := by
    simp only [oraclePrefixMux, oraclePrefixGate, gateIndex,
      dite_eq_right (by omega : ¬(oraclePrefixPhaseGate width j 1).val < oraclePrefixWidth width),
      dite_eq_right (by omega : (oraclePrefixPhaseGate width j 1).val ≠ oraclePrefixWidth width),
      hmod, hdiv, dite_eq_left, Fin.val_one, Fin.val_cast]
    congr 1
  change (oraclePrefixMux width).evalGate Q input gateIndex = _
  rw [OracleCircuit.evalGate.eq_def, hg]
  exact congrArg₂ (· && ·) (oraclePrefixMux_query width Q input j)
    (oraclePrefixMux_input width Q input ⟨width + j.val, by
      have hj := j.isLt
      unfold oraclePrefixWidth
      omega⟩)

end RelativizedClasses
