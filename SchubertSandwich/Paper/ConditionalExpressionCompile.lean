import SchubertSandwich.Paper.ConditionalCompiledWire
import SchubertSandwich.Paper.ConditionalRationalExpressions

/-! # Compiling rational expressions with their exact gate costs -/

noncomputable section

namespace Sandwich

/-- Emit gates in expression order, leaving existing inputs as wire references. -/
def RationalWireExpr.compile {ι : Type*} : RationalWireExpr ι → CompiledWire ι
  | .wire w => CompiledWire.input w
  | .literal c => CompiledWire.literal c
  | .add a b => CompiledWire.binary .add a.compile b.compile
  | .sub a b => CompiledWire.binary .sub a.compile b.compile
  | .mul a b => CompiledWire.binary .mul a.compile b.compile
  | .div a b => CompiledWire.binary .div a.compile b.compile

/-- The compiler emits exactly the stipulated number of gates. -/
theorem RationalWireExpr.compile_size {ι : Type*} (e : RationalWireExpr ι) :
    e.compile.program.size = e.gates := by
  induction e <;> simp_all
    [RationalWireExpr.compile, RationalWireExpr.gates, CompiledWire.binary_size] <;> rfl

/-- The compiler's output evaluates to the expression on every assignment. -/
theorem RationalWireExpr.compile_value {ι : Type*} (e : RationalWireExpr ι) (x : ι → ℝ) :
    e.compile.value x = e.eval x := by
  induction e <;> simp_all [RationalWireExpr.compile, RationalWireExpr.eval,
    CompiledWire.input_value, CompiledWire.literal_value, CompiledWire.binary_value, WireBinOp.eval]

/-- The compiler preserves the literal bound and every denominator positivity condition. -/
theorem RationalWireExpr.compile_valid {ι : Type*} (e : RationalWireExpr ι)
    {D : Set (ι → ℝ)} {B : ℕ} (he : e.Valid D B) :
    e.compile.program.Valid D B := by
  induction e with
  | wire w => exact CompiledWire.input_valid w D B
  | literal c => exact CompiledWire.literal_valid c D he
  | add a b ih₁ ih₂ =>
    exact CompiledWire.binary_valid .add _ _ (ih₁ he.1) (ih₂ he.2) (by intro h; cases h)
  | sub a b ih₁ ih₂ =>
    exact CompiledWire.binary_valid .sub _ _ (ih₁ he.1) (ih₂ he.2) (by intro h; cases h)
  | mul a b ih₁ ih₂ =>
    exact CompiledWire.binary_valid .mul _ _ (ih₁ he.1) (ih₂ he.2) (by intro h; cases h)
  | div a b ih₁ ih₂ =>
    refine CompiledWire.binary_valid .div _ _ (ih₁ he.1) (ih₂ he.2.1) ?_
    intro _ x hx
    rw [compile_value]
    exact he.2.2 x hx

end Sandwich
