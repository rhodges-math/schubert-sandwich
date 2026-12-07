import SchubertSandwich.Permanents.CircuitCookLevinDNF

/-! # A formula with a designated gate output

A final copy gate makes the output the last variable, independent of the
shape of the formula and the signs on its input wires.
-/

namespace Permanents

open Complexity.SAT

/-- Compile the formula with its value on the last, positive wire. -/
def circuitFormula (width : ℕ) (one zero : Lit) (terms : List (List Lit)) : List CircuitGate :=
  let result := circuitDNF width one zero terms
  result.1 ++ [CircuitGate.or result.2 result.2]

/-- The number of gates is determined by the list of term lengths. -/
theorem circuitFormula_length (width : ℕ) (one zero : Lit) (terms : List (List Lit)) :
    (circuitFormula width one zero terms).length =
      (terms.map List.length).sum + terms.length + 1 := by
  rw [circuitFormula, List.length_append, circuitDNF_length, List.length_singleton]

/-- A formula uses only earlier wires, including in its final copy gate. -/
theorem circuitFormula_ordered {width : ℕ} {one zero : Lit} {terms : List (List Lit)}
    (hone : one.var < width) (hzero : zero.var < width)
    (hterms : ∀ term ∈ terms, ∀ wire ∈ term, wire.var < width) :
    circuitGatesInOrder width (circuitFormula width one zero terms) := by
  obtain ⟨horder, hout⟩ := circuitDNF_ordered hone hzero hterms
  exact circuitGatesInOrder_append horder ⟨⟨hout, hout⟩, trivial⟩

/-- The last variable of the compiled formula equals its Boolean evaluation. -/
theorem circuitFormula_eval (a : Assignment) {one zero : Lit} (terms : List (List Lit))
    (hone : one.var < a.length) (hzero : zero.var < a.length)
    (htrue : one.eval a = true) (hfalse : zero.eval a = false)
    (hterms : ∀ term ∈ terms, ∀ wire ∈ term, wire.var < a.length) :
    let gates := circuitFormula a.length one zero terms
    (circuitTrace a gates).get (a.length + gates.length - 1) =
      terms.any fun term => term.all (Lit.eval a) := by
  let result := circuitDNF a.length one zero terms
  change (circuitTrace a (result.1 ++ [CircuitGate.or result.2 result.2])).get
    (a.length + (result.1 ++ [CircuitGate.or result.2 result.2]).length - 1) = _
  simp only [List.length_append, List.length_singleton, ← Nat.add_assoc, Nat.add_sub_cancel]
  rw [circuitTrace_snoc_get, CircuitGate.eval, Bool.or_self]
  exact circuitDNF_eval a terms hone hzero htrue hfalse hterms

end Permanents
