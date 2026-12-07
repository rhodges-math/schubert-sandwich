import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.OraclePrefixSelection
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.OracleParallelRepeat
import SchubertSandwich.RelativizedClasses.CircuitIteration.DnfCircuit

/-! # Mark the first delimiter of a bounded output tape -/

namespace RelativizedClasses

open Complexity CircuitIteration

/-- Payload bits are copied. Each delimiter flag tests its bit and negates all earlier tags. -/
def delimiterFlagLiteral (width wire _row slot : ℕ) : InputBit :=
  if slot = 0 then .literal false wire
  else if wire < width then .value true
  else if slot ≤ wire - width then .literal true (width + (slot - 1))
  else .value true

/-- A single conjunction per flag computes all first-delimiter tests. -/
abbrev delimiterFlagCircuit (width : ℕ) : ParallelBitCircuit :=
  dnfCircuit (oraclePrefixWidth width) 1 (width + 2) (delimiterFlagLiteral width)

private theorem delimiterFlagCircuit_eval_true (width : ℕ)
    (input : Fin (oraclePrefixWidth width) → Bool) (wire : Fin (oraclePrefixWidth width)) :
    (delimiterFlagCircuit width).eval input wire = true ↔
      ∀ slot < width + 2, (delimiterFlagLiteral width wire.val 0 slot).eval input = true := by
  change (dnfCircuit (oraclePrefixWidth width) 1 (width + 2) (delimiterFlagLiteral width)).eval
    input wire = true ↔ _
  rw [dnfCircuit_eval]
  simp [List.all_eq_true, List.range_one]

/-- The non-tag part of the result is exactly the original data bits. -/
theorem delimiterFlagCircuit_value (width : ℕ) (input : Fin (oraclePrefixWidth width) → Bool)
    (wire : Fin (oraclePrefixWidth width)) (hw : wire.val < width) :
    (delimiterFlagCircuit width).eval input wire = input wire := by
  apply Bool.eq_iff_iff.mpr
  rw [delimiterFlagCircuit_eval_true]
  constructor
  · intro h
    have hz := h 0 (Nat.zero_lt_succ _)
    simpa [delimiterFlagLiteral, InputBit.eval, wire.isLt] using hz
  · intro h slot _
    by_cases hs : slot = 0
    · subst slot
      simpa [delimiterFlagLiteral, InputBit.eval, wire.isLt] using h
    · simp [delimiterFlagLiteral, InputBit.eval, hs, hw]

/-- The tag holds exactly at cells that contain a delimiter and have none before them. -/
theorem delimiterFlagCircuit_flag_true (width : ℕ)
    (input : Fin (oraclePrefixWidth width) → Bool) (j : Fin (width + 1)) :
    oraclePrefixFlag width ((delimiterFlagCircuit width).eval input) j = true ↔
      oraclePrefixFlag width input j = true ∧
        ∀ k : Fin (width + 1), k.val < j.val → oraclePrefixFlag width input k = false := by
  let wire : Fin (oraclePrefixWidth width) := ⟨width + j.val, by
    have hj := j.isLt
    unfold oraclePrefixWidth
    omega⟩
  change (delimiterFlagCircuit width).eval input wire = true ↔ _
  have hwire : wire.val = width + j.val := rfl
  have hpast : ¬wire.val < width := by omega
  have hstart : wire.val - width = j.val := Nat.add_sub_cancel_left _ _
  have slot0 : (delimiterFlagLiteral width wire.val 0 0).eval input =
      oraclePrefixFlag width input j := by
    simp [delimiterFlagLiteral, InputBit.eval, wire.isLt]
    rfl
  rw [delimiterFlagCircuit_eval_true]
  constructor
  · intro h
    refine ⟨slot0 ▸ h 0 (by omega), fun k hk => ?_⟩
    have hk' : k.val + 1 ≤ wire.val - width := by omega
    have hpin : width + k.val < oraclePrefixWidth width := by
      have hb := k.isLt
      unfold oraclePrefixWidth
      omega
    have hv := h (k.val + 1) (by have hk0 := k.isLt; omega)
    simp only [delimiterFlagLiteral, ite_eq_right (by omega : k.val + 1 ≠ 0), ite_eq_right hpast,
      ite_eq_left hk', Nat.add_sub_cancel, InputBit.eval, dite_eq_left hpin, Bool.xor_true,
      Bool.not_eq_true_eq_eq_false] at hv
    exact hv
  · rintro ⟨hcurrent, hbefore⟩ slot _
    by_cases hs : slot = 0
    · subst slot
      exact slot0.trans hcurrent
    · by_cases hb : slot ≤ wire.val - width
      · let k : Fin (width + 1) := ⟨slot - 1, by have hj := j.isLt; omega⟩
        have hk : k.val < j.val := by dsimp only [k]; omega
        have hpin : width + (slot - 1) < oraclePrefixWidth width := by
          have h := k.isLt
          unfold k at h
          unfold oraclePrefixWidth
          omega
        simp only [delimiterFlagLiteral, ite_eq_right hs, ite_eq_right hpast, ite_eq_left hb,
          InputBit.eval, dite_eq_left hpin, Bool.xor_true, Bool.not_eq_true_eq_eq_false]
        exact hbefore k hk
      · simp [delimiterFlagLiteral, InputBit.eval, hs, hpast, hb]

/-- A first marker at the computed output length gives exactly one flag. -/
theorem delimiterFlagCircuit_unique (width : ℕ)
    (input : Fin (oraclePrefixWidth width) → Bool) (endIndex : Fin (width + 1))
    (marker : oraclePrefixFlag width input endIndex = true)
    (earlier : ∀ j : Fin (width + 1), j.val < endIndex.val → oraclePrefixFlag width input j
      = false) :
    ∀ j, oraclePrefixFlag width ((delimiterFlagCircuit width).eval input) j = true ↔ j
      = endIndex := by
  intro j
  rw [delimiterFlagCircuit_flag_true]
  constructor
  · rintro ⟨hj, hbefore⟩
    apply Fin.ext
    rcases lt_trichotomy j.val endIndex.val with h | he | h
    · exact (Bool.false_ne_true ((earlier j h).symm.trans hj)).elim
    · exact he
    · exact (Bool.false_ne_true ((hbefore endIndex h).symm.trans marker)).elim
  · rintro rfl
    exact ⟨marker, earlier⟩

end RelativizedClasses

