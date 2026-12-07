import SchubertSandwich.Permanents.CircuitCookLevinTrace
import Mathlib.Data.List.OfFn

/-! # Parsimonious circuit encoding

The accepting literal is asserted after all gate equations. Restriction to the
input wires is a bijection between satisfying assignments and accepting inputs.
-/

namespace Permanents

open Complexity.SAT

/-- A Boolean circuit with sequentially numbered gates and one signed output wire. -/
structure BooleanCircuit where
  /-- Number of free input bits. -/
  inputs : ℕ
  /-- The gates in evaluation order. -/
  gates : List CircuitGate
  /-- The literal tested for acceptance. -/
  output : Lit
  ordered : circuitGatesInOrder inputs gates
  output_lt : output.var < inputs + gates.length

/-- The number of variables used by the inputs and gate outputs. -/
def BooleanCircuit.width (c : BooleanCircuit) : ℕ :=
  c.inputs + c.gates.length

/-- The circuit's output on a list of input bits. -/
def BooleanCircuit.eval (c : BooleanCircuit) (a : Assignment) : Bool :=
  c.output.eval (circuitTrace a c.gates)

/-- The gate equations and a unit clause asserting the accepting output. -/
def BooleanCircuit.cnf (c : BooleanCircuit) : CNF :=
  circuitGateCNF c.inputs c.gates ++ [[c.output]]

/-- A satisfying assignment above a fixed prefix is precisely its accepting evaluation trace. -/
theorem BooleanCircuit.cnf_eval_iff (c : BooleanCircuit) {a b : Assignment}
    (ha : a.length = c.inputs) (hb : b.length = c.width) (hp : a <+: b) :
    c.cnf.eval b = true ↔ b = circuitTrace a c.gates ∧ c.eval a = true := by
  have horder : circuitGatesInOrder a.length c.gates := by simpa only [ha] using c.ordered
  have hlen : b.length = a.length + c.gates.length := by simpa only [ha, BooleanCircuit.width]
  have hgate : (circuitGateCNF c.inputs c.gates).eval b = true ↔
      b = circuitTrace a c.gates := by
    rw [← ha]
    exact (and_iff_right hp).symm.trans (circuitGateCNF_extension horder hlen)
  simp only [BooleanCircuit.cnf, CNF.eval_append, CNF.eval_cons, CNF.eval_nil, Clause.eval,
    List.any_cons, List.any_nil, Bool.and_true, Bool.or_false, Bool.and_eq_true, hgate]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, h⟩

private def BooleanCircuit.inputBits (c : BooleanCircuit) (a : Fin c.width → Bool) :
    Fin c.inputs → Bool :=
  fun i => a (Fin.castLE (Nat.le_add_right c.inputs c.gates.length) i)

private theorem BooleanCircuit.inputBits_prefix (c : BooleanCircuit) (a : Fin c.width → Bool) :
    List.ofFn (c.inputBits a) <+: List.ofFn a := by
  apply List.prefix_iff_getElem.mpr
  have hle : (List.ofFn (c.inputBits a)).length ≤ (List.ofFn a).length := by
    rw [List.length_ofFn, List.length_ofFn]
    exact Nat.le_add_right _ _
  refine ⟨hle, ?_⟩
  intro i hi
  simp only [List.getElem_ofFn, BooleanCircuit.inputBits]
  exact congrArg a (Fin.ext rfl)

private def BooleanCircuit.extendBits (c : BooleanCircuit) (a : Fin c.inputs → Bool) :
    Fin c.width → Bool :=
  fun i => (circuitTrace (List.ofFn a) c.gates)[i.val]'(by
    rw [circuitTrace_length, List.length_ofFn]
    exact i.isLt)

private theorem BooleanCircuit.extendBits_ofFn (c : BooleanCircuit) (a : Fin c.inputs → Bool) :
    List.ofFn (c.extendBits a) = circuitTrace (List.ofFn a) c.gates := by
  apply List.ext_getElem
  · rw [List.length_ofFn, circuitTrace_length, List.length_ofFn]
    rfl
  · intro i ha hb
    simp only [List.getElem_ofFn, BooleanCircuit.extendBits]

/-- Satisfying assignments correspond to accepting input assignments by restriction
and evaluation. -/
def BooleanCircuit.satisfyingEquiv (c : BooleanCircuit) :
    FiniteSatisfyingAssignment c.width c.cnf ≃
      {a : Fin c.inputs → Bool // c.eval (List.ofFn a) = true} where
  toFun b := ⟨c.inputBits b.val, ((c.cnf_eval_iff List.length_ofFn List.length_ofFn
    (c.inputBits_prefix b.val)).mp b.property).2⟩
  invFun a := ⟨c.extendBits a.val, by
    rw [c.extendBits_ofFn]
    have hlen : (circuitTrace (List.ofFn a.val) c.gates).length = c.width := by
      rw [circuitTrace_length, List.length_ofFn]
      rfl
    exact (c.cnf_eval_iff List.length_ofFn hlen (circuitTrace_prefix _ _)).mpr
      ⟨rfl, a.property⟩⟩
  left_inv b := by
    apply Subtype.ext
    apply List.ofFn_injective
    rw [c.extendBits_ofFn]
    exact ((c.cnf_eval_iff List.length_ofFn List.length_ofFn
      (c.inputBits_prefix b.val)).mp b.property).1.symm
  right_inv a := by
    apply Subtype.ext
    apply List.ofFn_injective
    have hp := List.prefix_iff_eq_take.mp (c.inputBits_prefix (c.extendBits a.val))
    have ha := List.prefix_iff_eq_take.mp (circuitTrace_prefix (List.ofFn a.val) c.gates)
    simp only [List.length_ofFn, c.extendBits_ofFn] at hp ha
    exact hp.trans ha.symm

end Permanents
