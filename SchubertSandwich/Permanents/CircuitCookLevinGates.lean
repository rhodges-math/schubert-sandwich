import SchubertSandwich.Permanents.MatrixCNFGates

/-! # Boolean gate equations

A circuit uses constant gates and binary disjunctions of signed wires. The target
formula has one variable for each input or gate output. A gate's inputs refer to
previous variables, so the formula fixes its output uniquely.
-/

namespace Permanents

open Complexity.SAT

/-- A constant gate or a binary OR on signed circuit wires. -/
inductive CircuitGate where
  | constant (value : Bool)
  | or (left right : Lit)
  deriving DecidableEq

/-- Every input wire of the gate precedes the given index. -/
def CircuitGate.inputsLt (width : ℕ) : CircuitGate → Prop
  | .constant _ => True
  | .or left right => left.var < width ∧ right.var < width

/-- Evaluate a gate on the values of its input wires. -/
def CircuitGate.eval (a : Assignment) : CircuitGate → Bool
  | .constant value => value
  | .or left right => left.eval a || right.eval a

/-- Assert the gate equation with the given output variable. -/
def CircuitGate.clauses (output : ℕ) : CircuitGate → CNF
  | .constant value => [[⟨value, output⟩]]
  | .or left right => orGateClauses output left right

/-- The gate clauses are equivalent to the single Boolean gate equation. -/
theorem CircuitGate.clauses_eval (gate : CircuitGate) (output : ℕ) (a : Assignment) :
    (gate.clauses output).eval a = true ↔ a.get output = gate.eval a := by
  cases gate with
  | constant value =>
      simp only [CircuitGate.clauses, CircuitGate.eval, CNF.eval_cons, CNF.eval_nil,
        Bool.and_true, Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval]
      exact beq_iff_eq
  | or left right =>
      exact orGateClauses_eval a output left right

/-- Assignments that agree before the output index give the same gate value. -/
theorem CircuitGate.eval_eq_of_agree {gate : CircuitGate} {width : ℕ} {a b : Assignment}
    (h : gate.inputsLt width) (hab : ∀ i < width, a.get i = b.get i) :
    gate.eval a = gate.eval b := by
  cases gate with
  | constant _ => rfl
  | or left right =>
      change (left.eval a || right.eval a) = (left.eval b || right.eval b)
      rw [Lit.eval_eq_of_agree a b left (hab _ h.1), Lit.eval_eq_of_agree a b right (hab _ h.2)]

end Permanents
