import SchubertSandwich.Paper.ConditionalRationalProgramGate
import SchubertSandwich.Paper.ConditionalRationalProgramInputs

/-! # Combining rational programs with a designated output wire -/

noncomputable section

namespace Sandwich

open RealAlgebraicSets

/-- The binary operations supported by an arithmetic gate. -/
inductive WireBinOp
  | add | sub | mul | div

/-- Evaluate the chosen binary operation on two real values. -/
def WireBinOp.eval : WireBinOp → ℝ → ℝ → ℝ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

/-- Form the binary gate for two wire references. -/
def WireBinOp.gate {α : Type*} : WireBinOp → α → α → ArithmeticGate α
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div

/-- An arithmetic program with an output reference, which can also be an input. -/
structure CompiledWire (ι : Type*) where
  /-- The gate list. -/
  program : TargetRationalProgram ι
  /-- An original coordinate or a gate value to read. -/
  output : ι ⊕ Fin program.size

namespace CompiledWire

/-- Read the source coordinate or designated gate of the compiled wire. -/
def value {ι : Type*} (p : CompiledWire ι) (x : ι → ℝ) : ℝ :=
  Sum.elim x (p.program.eval x) p.output

private def empty {ι : Type*} : TargetRationalProgram ι where
  size := 0
  gate i := Fin.elim0 i

/-- A reference to the input needs no arithmetic gates. -/
def input {ι : Type*} (i : ι) : CompiledWire ι := ⟨empty, .inl i⟩

/-- A scalar literal is emitted as one gate. -/
def literal {ι : Type*} (q : ℚ) : CompiledWire ι :=
  let gate := ArithmeticGate.constant (σ := ι ⊕ Fin empty.size) (q : ℝ)
  ⟨empty.push gate, .inr (empty.newWire gate)⟩

/-- An input reference reads its coordinate. -/
theorem input_value {ι : Type*} (i : ι) (x : ι → ℝ) : (input i).value x = x i := rfl

/-- The literal emitter reads the requested rational constant. -/
theorem literal_value {ι : Type*} (q : ℚ) (x : ι → ℝ) :
    (literal q : CompiledWire ι).value x = q :=
  empty.push_newWire (.constant (q : ℝ)) x

/-- An input reference satisfies all width and positivity conditions. -/
theorem input_valid {ι : Type*} (i : ι) (D : Set (ι → ℝ)) (B : ℕ) :
    (input i).program.Valid D B :=
  fun j => Fin.elim0 j

/-- The literal emitter preserves the width bound exactly. -/
theorem literal_valid {ι : Type*} (q : ℚ) (D : Set (ι → ℝ)) {B : ℕ}
    (hq : q.num.natAbs.size + q.den.size ≤ B) : (literal q : CompiledWire ι).program.Valid D B :=
  empty.push_valid (.constant (q : ℝ)) (fun j => Fin.elim0 j) ⟨q, rfl, hq⟩

private def merged {ι : Type*} (a b : CompiledWire ι) : TargetRationalProgram ι :=
  a.program.append (b.program.renameVariables Sum.inl)

private def leftWire {ι : Type*} (a b : CompiledWire ι) : ι ⊕ Fin (merged a b).size :=
  Sum.map id (a.program.firstGate (b.program.renameVariables Sum.inl)) a.output

private def rightWire {ι : Type*} (a b : CompiledWire ι) : ι ⊕ Fin (merged a b).size :=
  Sum.map id (a.program.lastGate (b.program.renameVariables Sum.inl)) b.output

private theorem leftWire_value {ι : Type*} (a b : CompiledWire ι) (x : ι → ℝ) :
    Sum.elim x ((merged a b).eval x) (leftWire a b) = a.value x := by
  unfold leftWire value
  cases a.output with
  | inl i => rfl
  | inr i =>
    exact (a.program.append_eval (b.program.renameVariables Sum.inl) x).1 i

private theorem rightWire_value {ι : Type*} (a b : CompiledWire ι) (x : ι → ℝ) :
    Sum.elim x ((merged a b).eval x) (rightWire a b) = b.value x := by
  unfold rightWire value
  cases b.output with
  | inl i => rfl
  | inr i =>
    let r := b.program.renameVariables (Sum.inl : ι → ι ⊕ Fin a.program.size)
    exact ((a.program.append_eval r x).2 i).trans
      (b.program.eval_renameVariables Sum.inl (Sum.elim x (a.program.eval x)) i)

/-- Combine the two operand computations, followed by their single binary gate. -/
def binary {ι : Type*} (op : WireBinOp) (a b : CompiledWire ι) : CompiledWire ι :=
  let p := merged a b
  let g := op.gate (leftWire a b) (rightWire a b)
  ⟨p.push g, .inr (p.newWire g)⟩

/-- A binary expression needs the two operand programs and one additional gate. -/
theorem binary_size {ι : Type*} (op : WireBinOp) (a b : CompiledWire ι) :
    (binary op a b).program.size = a.program.size + b.program.size + 1 := rfl

/-- The new output equals the binary operation on the two previous values. -/
theorem binary_value {ι : Type*} (op : WireBinOp) (a b : CompiledWire ι) (x : ι → ℝ) :
    (binary op a b).value x = op.eval (a.value x) (b.value x) := by
  have hn := (merged a b).push_newWire (op.gate (leftWire a b) (rightWire a b)) x
  cases op <;>
    simpa only [binary, value, WireBinOp.gate, WireBinOp.eval, Sum.elim_inr,
      leftWire_value, rightWire_value] using hn

/-- The new gate is valid whenever the two operands are valid and a new denominator is positive. -/
theorem binary_valid {ι : Type*} (op : WireBinOp) (a b : CompiledWire ι) {D : Set (ι → ℝ)} {B : ℕ}
    (ha : a.program.Valid D B) (hb : b.program.Valid D B)
    (hden : op = .div → ∀ x ∈ D, 0 < b.value x) :
    (binary op a b).program.Valid D B := by
  have hr : (b.program.renameVariables (Sum.inl : ι → ι ⊕ Fin a.program.size)).Valid
      ((fun x => Sum.elim x (a.program.eval x)) '' D) B := by
    apply b.program.valid_renameVariables Sum.inl hb
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hm : (merged a b).Valid D B := a.program.append_valid _ D ha hr
  apply (merged a b).push_valid _ hm
  cases op with
  | add => trivial
  | sub => trivial
  | mul => trivial
  | div =>
    intro x hx
    rw [rightWire_value]
    exact hden rfl x hx

end CompiledWire

end Sandwich
