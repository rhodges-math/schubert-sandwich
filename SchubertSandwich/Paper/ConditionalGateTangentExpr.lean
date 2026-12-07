import SchubertSandwich.Paper.ConditionalRationalExpressions
import SchubertSandwich.Paper.ConditionalRationalProgramDerivative

/-! # Directional derivatives as local gate expressions -/

noncomputable section

namespace Sandwich

open RealAlgebraicSets

/-- The tangent expression uses saved values and tangents for the operands of a gate. -/
def gateTangentExpr {ι κ : Type*} (g : ArithmeticGate ι)
    (value tangent : ι → RationalWireExpr κ) : RationalWireExpr κ :=
  match g with
  | .constant _ => .literal 0
  | .add a b => .add (tangent a) (tangent b)
  | .sub a b => .sub (tangent a) (tangent b)
  | .mul a b => .add (.mul (tangent a) (value b)) (.mul (value a) (tangent b))
  | .div a b => .div (.sub (.mul (tangent a) (value b)) (.mul (value a) (tangent b)))
      (.mul (value b) (value b))

/-- Saved value wires and one-gate input tangents give bounded-size tangent expressions. -/
theorem gateTangentExpr_gates_le {ι κ : Type*} (g : ArithmeticGate ι)
    (value tangent : ι → RationalWireExpr κ) (hv : ∀ i, (value i).gates = 0)
    (ht : ∀ i, (tangent i).gates ≤ 1) : (gateTangentExpr g value tangent).gates ≤ 8 := by
  cases g with
  | constant _ => exact (by decide : 1 ≤ 8)
  | add a b | sub a b | mul a b | div a b =>
    have ha := ht a
    have hb := ht b
    simp only [gateTangentExpr, RationalWireExpr.gates, hv]
    omega

/-- The tangent expression has positive denominators under the original gate's division test. -/
theorem gateTangentExpr_valid {ι κ : Type*} (g : ArithmeticGate ι)
    (value tangent : ι → RationalWireExpr κ) {D : Set (κ → ℝ)} {B : ℕ} (hB : 1 ≤ B)
    (hv : ∀ i, (value i).Valid D B) (ht : ∀ i, (tangent i).Valid D B)
    (hg : match g with | .div _ b => ∀ y ∈ D, 0 < (value b).eval y | _ => True) :
    (gateTangentExpr g value tangent).Valid D B := by
  cases g with
  | constant _ =>
    have hz : (0 : ℚ).num.natAbs.size + (0 : ℚ).den.size = 1 := by decide
    simpa only [gateTangentExpr, RationalWireExpr.Valid, hz] using hB
  | add a b | sub a b => exact ⟨ht a, ht b⟩
  | mul a b => exact ⟨⟨ht a, hv b⟩, hv a, ht b⟩
  | div a b => exact ⟨⟨⟨ht a, hv b⟩, hv a, ht b⟩, ⟨hv b, hv b⟩,
      fun y hy => mul_pos (hg y hy) (hg y hy)⟩

/-- A local tangent expression implements the same recurrence as the program derivative. -/
theorem gateTangentExpr_eval {ι κ : Type*} (p : TargetRationalProgram ι)
    (x d : ι → ℝ) (i : Fin p.size) (value tangent : (ι ⊕ Fin i.val) → RationalWireExpr κ)
    (y : κ → ℝ)
    (hv : ∀ a, (value a).eval y = Sum.elim x (fun j : Fin i.val =>
      p.eval x ⟨j.val, j.isLt.trans i.isLt⟩) a)
    (ht : ∀ a, (tangent a).eval y = Sum.elim d (fun j : Fin i.val =>
      p.tangent x d ⟨j.val, j.isLt.trans i.isLt⟩) a) :
    (gateTangentExpr (p.gate i) value tangent).eval y = p.tangent x d i := by
  rw [TargetRationalProgram.tangent]
  cases p.gate i <;> simp only [gateTangentExpr, RationalWireExpr.eval, hv, ht, Rat.cast_zero]

end Sandwich
