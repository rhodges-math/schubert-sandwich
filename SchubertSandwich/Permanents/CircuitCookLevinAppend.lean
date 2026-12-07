import SchubertSandwich.Permanents.CircuitCookLevinCounting

/-! # Appending gates to an earlier circuit

Appending gates preserves every previously defined wire. The new output is
the evaluation of its gate on the earlier assignment.
-/

namespace Permanents

open Complexity.SAT

/-- An ordered circuit can be continued by gates whose indices start at its width. -/
theorem circuitGatesInOrder_append {width : ℕ} {first second : List CircuitGate}
    (ha : circuitGatesInOrder width first)
    (hb : circuitGatesInOrder (width + first.length) second) :
    circuitGatesInOrder width (first ++ second) := by
  induction first generalizing width with
  | nil => simpa using hb
  | cons gate rest ih =>
      refine ⟨ha.1, ih ha.2 ?_⟩
      have hlen : width + (gate :: rest).length = width + 1 + rest.length := by
        simp only [List.length_cons]
        omega
      rwa [hlen] at hb

/-- Evaluation of a concatenated gate list proceeds through the first list. -/
theorem circuitTrace_append (a : Assignment) (first second : List CircuitGate) :
    circuitTrace a (first ++ second) = circuitTrace (circuitTrace a first) second := by
  induction first generalizing a with
  | nil => rfl
  | cons gate rest ih => exact ih (a ++ [gate.eval a])

/-- Appending gates leaves the assignment on all old wires unchanged. -/
theorem circuitTrace_append_get (a : Assignment) (first second : List CircuitGate)
    {index : ℕ} (h : index < a.length + first.length) :
    (circuitTrace a (first ++ second)).get index = (circuitTrace a first).get index := by
  rw [circuitTrace_append]
  obtain ⟨tail, htail⟩ := circuitTrace_prefix (circuitTrace a first) second
  rw [← htail]
  have hi : index < (circuitTrace a first).length := by rwa [circuitTrace_length]
  simp only [Assignment.get, List.getElem?_append_left hi]

/-- The gate appended at the next output index contributes exactly its Boolean value. -/
theorem circuitTrace_snoc_get (a : Assignment) (first : List CircuitGate)
    (gate : CircuitGate) :
    (circuitTrace a (first ++ [gate])).get (a.length + first.length) =
      gate.eval (circuitTrace a first) := by
  rw [circuitTrace_append, ← circuitTrace_length]
  change (circuitTrace a first ++ [gate.eval (circuitTrace a first)]).get
    (circuitTrace a first).length = _
  simp only [Assignment.get, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

end Permanents
