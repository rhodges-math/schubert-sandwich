import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.OraclePrefixStages

/-! # Exact correctness of the oracle prefix selection -/

namespace RelativizedClasses

open Complexity
open scoped Classical

/-- The accumulator after a specified number of lengths have been considered. -/
def oraclePrefixAccumulator (width done : ℕ) (h : done ≤ width + 1) :
    Fin (oraclePrefixGates width) :=
  ⟨oraclePrefixWidth width + 3 * done, by unfold oraclePrefixGates; omega⟩

/-- Each iteration adds the oracle answer for its length only when that length is designated. -/
theorem oraclePrefixMux_accumulate (width : ℕ) (Q : Language)
    (input : Fin (oraclePrefixWidth width) → Bool) (j : Fin (width + 1)) :
    (oraclePrefixMux width).evalGate Q input (oraclePrefixAccumulator width (j.val + 1) j.isLt) =
      ((oraclePrefixMux width).evalGate Q input (oraclePrefixAccumulator width j.val j.isLt.le) ||
        (decide (oraclePrefixPayload width input j ∈ Q) && oraclePrefixFlag width input j)) := by
  classical
  let gateIndex := oraclePrefixPhaseGate width j 2
  have hi : oraclePrefixAccumulator width (j.val + 1) j.isLt = gateIndex := by
    apply Fin.ext
    simp only [oraclePrefixAccumulator, gateIndex, oraclePrefixPhaseGate, Fin.val_mk]
    omega
  have hoff : gateIndex.val - oraclePrefixWidth width - 1 = 3 * j.val + 2 := by
    simp only [gateIndex, oraclePrefixPhaseGate, Fin.val_mk]
    omega
  have hmod : (gateIndex.val - oraclePrefixWidth width - 1) % 3 = 2 := by
    rw [hoff, Nat.mul_add_mod_self_left]
  have hG : (oraclePrefixMux width).gate gateIndex =
      .disj ⟨(oraclePrefixAccumulator width j.val j.isLt.le).val, by
        simp only [oraclePrefixAccumulator, gateIndex, oraclePrefixPhaseGate, Fin.val_mk]
        omega⟩ ⟨(oraclePrefixPhaseGate width j 1).val, by
          simp only [gateIndex, oraclePrefixPhaseGate, Fin.val_mk]
          omega⟩ := by
    have above : oraclePrefixWidth width < gateIndex.val := by
      simp only [gateIndex, oraclePrefixPhaseGate, Fin.val_mk]
      omega
    simp only [oraclePrefixMux, oraclePrefixGate,
      dite_eq_right (by omega : ¬gateIndex.val < oraclePrefixWidth width),
      dite_eq_right (by omega : gateIndex.val ≠ oraclePrefixWidth width), hmod,
      show ¬(2 : ℕ) = 0 by decide, show ¬(2 : ℕ) = 1 by decide, dite_false]
    congr 1
    apply Fin.ext
    simp only [oraclePrefixAccumulator, gateIndex, oraclePrefixPhaseGate, Fin.val_mk]
    omega
  rw [hi, OracleCircuit.evalGate.eq_def, hG]
  exact congrArg (fun p => _ || p) (oraclePrefixMux_mask width Q input j)

/-- The accumulator records exactly those designated query lengths already visited. -/
theorem oraclePrefixMux_accumulator_true (width : ℕ) (Q : Language)
    (input : Fin (oraclePrefixWidth width) → Bool) (done : ℕ) (h : done ≤ width + 1) :
    (oraclePrefixMux width).evalGate Q input (oraclePrefixAccumulator width done h) = true ↔
      ∃ j : Fin (width + 1), j.val < done ∧ oraclePrefixFlag width input j = true ∧
        oraclePrefixPayload width input j ∈ Q := by
  classical
  induction done with
  | zero =>
    have hs : oraclePrefixAccumulator width 0 h = oraclePrefixStartGate width := Fin.ext (by
      simp [oraclePrefixAccumulator, oraclePrefixStartGate])
    simp [hs, oraclePrefixMux_start]
  | succ done ih =>
    let j : Fin (width + 1) := ⟨done, h⟩
    have he := oraclePrefixMux_accumulate width Q input j
    rw [he, Bool.or_eq_true]
    rw [show (oraclePrefixMux width).evalGate Q input
        (oraclePrefixAccumulator width j.val j.isLt.le) = true ↔
        _ from ih j.isLt.le]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi, hf, hq⟩ | ⟨hq, hf⟩)
      · exact ⟨i, Nat.lt_succ_of_lt hi, hf, hq⟩
      · exact ⟨j, Nat.lt_succ_self _, hf, hq⟩
    · rintro ⟨i, hi, hf, hq⟩
      by_cases eq : i.val = done
      · have hs : i = j := Fin.ext eq
        exact Or.inr ⟨hs ▸ hq, hs ▸ hf⟩
      · exact Or.inl ⟨i, by omega, hf, hq⟩

/-- A unique length flag makes the output exactly membership of the corresponding prefix. -/
theorem oraclePrefixMux_spec (width : ℕ) (Q : Language)
    (input : Fin (oraclePrefixWidth width) → Bool) (length : Fin (width + 1))
    (flags : ∀ j, oraclePrefixFlag width input j = true ↔ j = length) :
    (oraclePrefixMux width).eval Q input = true ↔ oraclePrefixPayload width input length ∈ Q := by
  have ho : (oraclePrefixMux width).output = oraclePrefixAccumulator width (width + 1) le_rfl := by
    apply Fin.ext
    change oraclePrefixGates width - 1 = oraclePrefixWidth width + 3 * (width + 1)
    unfold oraclePrefixGates
    omega
  unfold OracleCircuit.eval
  rw [ho, oraclePrefixMux_accumulator_true]
  constructor
  · rintro ⟨j, _, hj, hq⟩
    exact (flags j).mp hj ▸ hq
  · exact fun h => ⟨length, length.isLt, (flags length).mpr rfl, h⟩

end RelativizedClasses
