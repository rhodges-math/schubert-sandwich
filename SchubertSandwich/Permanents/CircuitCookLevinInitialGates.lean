import SchubertSandwich.Permanents.CircuitCookLevinAppend

/-! # Gates reading only the inputs

When every gate reads the same initial assignment, evaluation simply appends
the list of gate values in order.
-/

namespace Permanents

open Complexity.SAT

private theorem CircuitGate.inputsLt_mono {gate : CircuitGate} {width upper : ℕ}
    (h : gate.inputsLt width) (hle : width ≤ upper) : gate.inputsLt upper := by
  cases gate with
  | constant => trivial
  | or => exact ⟨h.1.trans_le hle, h.2.trans_le hle⟩

/-- A list of input-only gates is in topological order. -/
theorem circuitGatesInOrder_of_initial {width : ℕ} {gates : List CircuitGate}
    (h : ∀ gate ∈ gates, gate.inputsLt width) : circuitGatesInOrder width gates := by
  induction gates generalizing width with
  | nil => trivial
  | cons gate rest ih =>
      exact ⟨h gate (List.mem_cons_self ..), ih fun g hg =>
        CircuitGate.inputsLt_mono (h g (List.mem_cons_of_mem _ hg)) (Nat.le_succ _)⟩

/-- The trace of independent gates is their input evaluations appended to the input. -/
theorem circuitTrace_inputs (a : Assignment) (gates : List CircuitGate)
    (h : ∀ gate ∈ gates, gate.inputsLt a.length) :
    circuitTrace a gates = a ++ gates.map (CircuitGate.eval a) := by
  induction gates generalizing a with
  | nil => simp [circuitTrace]
  | cons gate rest ih =>
      let extended := a ++ [gate.eval a]
      have hrest : ∀ g ∈ rest, g.inputsLt extended.length := by
        intro g hg
        exact CircuitGate.inputsLt_mono (h g (List.mem_cons_of_mem _ hg))
          (by simp [extended])
      have hmap : rest.map (CircuitGate.eval extended) = rest.map (CircuitGate.eval a) := by
        apply List.map_congr_left
        intro g hg
        apply CircuitGate.eval_eq_of_agree (h g (List.mem_cons_of_mem _ hg))
        intro i hi
        simp only [extended, Assignment.get, List.getElem?_append_left hi]
      change circuitTrace extended rest = _
      rw [ih extended hrest, hmap]
      simp only [extended, List.append_assoc, List.singleton_append, List.map_cons]

/-- An initial gate's assigned variable reads its independent value. -/
theorem circuitTrace_inputs_get (a : Assignment) (gates : List CircuitGate)
    (h : ∀ gate ∈ gates, gate.inputsLt a.length) (i : Fin gates.length) :
    (circuitTrace a gates).get (a.length + i.val) = gates[i.val].eval a := by
  rw [circuitTrace_inputs a gates h]
  simp only [Assignment.get, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
    Option.map_some, Option.getD_some]

/-- A positive wire has the value of its assigned variable. -/
theorem circuitPositive_eval (a : Assignment) (index : ℕ) :
    (Lit.mk true index).eval a = a.get index := by
  change (a.get index == true) = a.get index
  cases a.get index <;> rfl

end Permanents
