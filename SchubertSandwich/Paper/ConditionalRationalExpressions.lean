import SchubertSandwich.Paper.ConditionalTargetCharts

/-! # Small rational expressions over already available wires -/

noncomputable section

namespace Sandwich

/-- Local gate expressions share previously published wires by reference. -/
inductive RationalWireExpr (ι : Type*)
  | wire (w : ι)
  | literal (q : ℚ)
  | add (left right : RationalWireExpr ι)
  | sub (left right : RationalWireExpr ι)
  | mul (left right : RationalWireExpr ι)
  | div (left right : RationalWireExpr ι)

/-- Interpret the expression on a wire assignment. -/
def RationalWireExpr.eval {ι : Type*} (x : ι → ℝ) : RationalWireExpr ι → ℝ
  | .wire w => x w
  | .literal q => q
  | .add a b => a.eval x + b.eval x
  | .sub a b => a.eval x - b.eval x
  | .mul a b => a.eval x * b.eval x
  | .div a b => a.eval x / b.eval x

/-- Computing a reference requires no gate. Every literal and operation costs one gate. -/
def RationalWireExpr.gates {ι : Type*} : RationalWireExpr ι → ℕ
  | .wire _ => 0
  | .literal _ => 1
  | .add a b | .sub a b | .mul a b | .div a b => a.gates + b.gates + 1

/-- All literals fit the common budget and all denominator values are positive. -/
def RationalWireExpr.Valid {ι : Type*} (D : Set (ι → ℝ)) (B : ℕ) :
    RationalWireExpr ι → Prop
  | .wire _ => True
  | .literal q => q.num.natAbs.size + q.den.size ≤ B
  | .add a b | .sub a b | .mul a b => a.Valid D B ∧ b.Valid D B
  | .div a b => a.Valid D B ∧ b.Valid D B ∧ ∀ x ∈ D, 0 < b.eval x

end Sandwich
