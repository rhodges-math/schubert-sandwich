import SchubertSandwich.Permanents.CircuitCookLevinFold

/-! # Direct addressing of the fold gates

An OR fold reads the next wire and the preceding output. The output of a
nonempty fold is at its last gate index.
-/

namespace Permanents

open Complexity.SAT

/-- Read one gate of a disjunction directly from its index. -/
theorem circuitOr_gate (width : ℕ) (initial : Lit) (wires : List Lit)
    (index : ℕ) (h : index < wires.length) :
    (circuitOr width initial wires).1[index]? =
      some (CircuitGate.or
        (if index = 0 then initial else ⟨true, width + index - 1⟩) wires[index]) := by
  induction wires generalizing width initial index with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons wire rest ih =>
      cases index with
      | zero => rfl
      | succ index =>
          have hi : index < rest.length := Nat.lt_of_succ_lt_succ h
          simp only [circuitOr, List.getElem?_cons_succ, List.getElem_cons_succ, Nat.succ_ne_zero,
            ite_false]
          rw [ih (width + 1) ⟨true, width⟩ index hi]
          by_cases hz : index = 0
          · subst index
            simp
          · simp only [ite_eq_right hz]
            have heq : width + 1 + index - 1 = width + index.succ - 1 := by omega
            rw [heq]

/-- A nonempty disjunction finishes on its last positive output wire. -/
theorem circuitOr_output (width : ℕ) (initial : Lit) (wires : List Lit)
    (h : 0 < wires.length) :
    (circuitOr width initial wires).2 = ⟨true, width + wires.length - 1⟩ := by
  induction wires generalizing width initial with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons wire rest ih =>
      cases rest with
      | nil => simp [circuitOr]
      | cons next rest =>
          change (circuitOr (width + 1) ⟨true, width⟩ (next :: rest)).2 = _
          rw [ih (width + 1) ⟨true, width⟩ (by simp)]
          congr 1
          simp only [List.length_cons]
          omega

/-- Conjunction gates read complemented wires in the ordinary OR fold layout. -/
theorem circuitAnd_gate (width : ℕ) (initial : Lit) (wires : List Lit)
    (index : ℕ) (h : index < wires.length) :
    (circuitAnd width initial wires).1[index]? =
      some (CircuitGate.or
        (if index = 0 then circuitComplement initial else ⟨true, width + index - 1⟩)
        (circuitComplement wires[index])) := by
  unfold circuitAnd
  have hm : index < (wires.map circuitComplement).length := by simpa only [List.length_map]
  rw [circuitOr_gate _ _ _ _ hm, List.getElem_map]

/-- A nonempty conjunction uses the negative literal on its last output wire. -/
theorem circuitAnd_output (width : ℕ) (initial : Lit) (wires : List Lit)
    (h : 0 < wires.length) :
    (circuitAnd width initial wires).2 = ⟨false, width + wires.length - 1⟩ := by
  have hm : 0 < (wires.map circuitComplement).length := by simpa only [List.length_map] using h
  dsimp only [circuitAnd]
  rw [circuitOr_output _ _ _ hm, List.length_map]
  rfl

end Permanents
