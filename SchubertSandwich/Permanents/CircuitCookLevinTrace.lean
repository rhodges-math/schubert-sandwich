import SchubertSandwich.Permanents.CircuitCookLevinGates

/-! # Unique circuit extensions

Each gate appends exactly one output bit. The finite assignment that solves
the complete system of gate equations is determined by its input prefix.
-/

namespace Permanents

open Complexity.SAT

/-- Gate inputs refer to the initial input or to a preceding gate output. -/
def circuitGatesInOrder (width : ℕ) : List CircuitGate → Prop
  | [] => True
  | gate :: rest => gate.inputsLt width ∧ circuitGatesInOrder (width + 1) rest

/-- The complete assignment obtained by evaluating gates in order. -/
def circuitTrace (a : Assignment) : List CircuitGate → Assignment
  | [] => a
  | gate :: rest => circuitTrace (a ++ [gate.eval a]) rest

/-- The equations for an ordered list of gates, with consecutive output indices. -/
def circuitGateCNF (width : ℕ) : List CircuitGate → CNF
  | [] => []
  | gate :: rest => gate.clauses width ++ circuitGateCNF (width + 1) rest

/-- A circuit trace includes one bit per input and one bit per gate. -/
theorem circuitTrace_length (a : Assignment) (gates : List CircuitGate) :
    (circuitTrace a gates).length = a.length + gates.length := by
  induction gates generalizing a with
  | nil => simp [circuitTrace]
  | cons gate rest ih =>
      simp only [circuitTrace, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Evaluation preserves the original input prefix. -/
theorem circuitTrace_prefix (a : Assignment) (gates : List CircuitGate) :
    a <+: circuitTrace a gates := by
  induction gates generalizing a with
  | nil => exact List.prefix_rfl
  | cons gate rest ih =>
      exact (List.prefix_append a [gate.eval a]).trans (ih (a ++ [gate.eval a]))

private theorem circuit_get_of_prefix {a b : Assignment} (hp : a <+: b) (i : ℕ)
    (hi : i < a.length) : b.get i = a.get i := by
  obtain ⟨tail, rfl⟩ := hp
  simp only [Assignment.get, List.getElem?_append_left hi]

private theorem circuit_get_next (a : Assignment) (bit : Bool) (tail : Assignment) :
    (a ++ bit :: tail).get a.length = bit := by
  simp only [Assignment.get, List.getElem?_append_right (Nat.le_refl a.length),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- A fixed input prefix has exactly one full assignment satisfying the gate equations. -/
theorem circuitGateCNF_extension {gates : List CircuitGate} {a b : Assignment}
    (hg : circuitGatesInOrder a.length gates) (hlen : b.length = a.length + gates.length) :
    (a <+: b ∧ (circuitGateCNF a.length gates).eval b = true) ↔
      b = circuitTrace a gates := by
  induction gates generalizing a b with
  | nil =>
      simpa only [circuitGateCNF, circuitTrace, CNF.eval_nil, and_true] using
        (show a <+: b ↔ b = a from ⟨fun h => (h.eq_of_length (by simpa using hlen.symm)).symm,
          fun h => by rw [h]⟩)
  | cons gate rest ih =>
      obtain ⟨hgate, hrest⟩ := hg
      let step := a ++ [gate.eval a]
      have hstep : step.length = a.length + 1 := by simp [step]
      have horder : circuitGatesInOrder step.length rest := by rwa [hstep]
      have hlen' : b.length = step.length + rest.length := by
        rw [hstep]
        simp only [List.length_cons] at hlen
        omega
      have htail := ih horder hlen'
      change
        (a <+: b ∧ (gate.clauses a.length ++ circuitGateCNF (a.length + 1) rest).eval b =
          true) ↔ b = circuitTrace step rest
      simp only [CNF.eval_append, Bool.and_eq_true, CircuitGate.clauses_eval]
      rw [← hstep] at ⊢
      constructor
      · rintro ⟨hp, hgateEq, hrestEq⟩
        have hgval := CircuitGate.eval_eq_of_agree hgate (circuit_get_of_prefix hp)
        have hnext : b.get a.length = gate.eval a := hgateEq.trans hgval
        obtain ⟨tail, rfl⟩ := hp
        cases tail with
        | nil =>
            simp only [List.append_nil, List.length_cons] at hlen
            omega
        | cons bit tail =>
            rw [circuit_get_next] at hnext
            apply htail.mp
            exact ⟨⟨tail, by simp only [step, List.append_assoc, List.singleton_append, hnext]⟩,
              hrestEq⟩
      · intro hb
        obtain ⟨hp, hrestEq⟩ := htail.mpr hb
        have hap : a <+: b := (List.prefix_append a [gate.eval a]).trans hp
        have hgval := CircuitGate.eval_eq_of_agree hgate (circuit_get_of_prefix hap)
        have hlt : a.length < step.length := by rw [hstep]; omega
        have heq := circuit_get_of_prefix hp _ hlt
        change b.get a.length = (a ++ [gate.eval a]).get a.length at heq
        rw [circuit_get_next a (gate.eval a) []] at heq
        exact ⟨hap, heq.trans hgval.symm, hrestEq⟩

end Permanents
