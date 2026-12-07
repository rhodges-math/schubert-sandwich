import SchubertSandwich.Paper.ConditionalDecoder.ExpressionLiteralTables
import SchubertSandwich.Paper.ConditionalLabelledWires

/-! # Compile an ordered family of labelled chart expressions -/

noncomputable section

namespace Sandwich

/-- Build one bundle using the named finite output order. -/
def LabelledWires.ofOrderedExpr {ι κ : Type*} {m : ℕ}
    (order : κ ≃ Fin m) (e : κ → RationalWireExpr ι) : LabelledWires ι κ :=
  let bundle := WireBundle.compile (e ∘ order.symm)
  ⟨bundle.program, bundle.output ∘ order⟩

/-- The explicit order changes only wire numbering. -/
theorem LabelledWires.ofOrderedExpr_value {ι κ : Type*} {m : ℕ}
    (order : κ ≃ Fin m) (e : κ → RationalWireExpr ι) (x : ι → ℝ) (i : κ) :
    (ofOrderedExpr order e).value x i = (e i).eval x := by
  change (WireBundle.compile (e ∘ order.symm)).value x (order i) = _
  rw [WireBundle.compile_value, Function.comp_apply, Equiv.symm_apply_apply]

/-- Numerical labels preserve the bundle's validity conditions. -/
theorem LabelledWires.ofOrderedExpr_valid {ι κ : Type*} {m : ℕ}
    (order : κ ≃ Fin m) (e : κ → RationalWireExpr ι) {D : Set (ι → ℝ)} {B : ℕ}
    (h : ∀ i, (e i).Valid D B) : (ofOrderedExpr order e).program.Valid D B :=
  WireBundle.compile_valid _ (fun _ => h _)

/-- The explicit order gives the same gate-count bound. -/
theorem LabelledWires.ofOrderedExpr_size_le {ι κ : Type*} {m : ℕ}
    (order : κ ≃ Fin m) (e : κ → RationalWireExpr ι) {B : ℕ} (h : ∀ i, (e i).gates ≤ B) :
    (ofOrderedExpr order e).program.size ≤ m * B := by
  unfold ofOrderedExpr
  rw [WireBundle.compile_size]
  calc
    _ ≤ ∑ _i : Fin m, B := Finset.sum_le_sum fun _ _ => h _
    _ = _ := by simp

/-- Retain each rational literal when starting a chart stage. -/
def LabelledWires.ofOrderedExprLiterals {ι κ : Type*} {m : ℕ}
    (order : κ ≃ Fin m) (e : κ → RationalWireExpr ι) :
    RationalProgramLiterals (ofOrderedExpr order e).program :=
  WireBundle.compileLiterals (e ∘ order.symm)

/-- Append one ordered bundle while using previous outputs by their wire references. -/
def LabelledWires.nextOrdered {ι κ γ : Type*} {m : ℕ} (order : γ ≃ Fin m)
    (p : LabelledWires ι κ) (e : γ → RationalWireExpr (ι ⊕ Fin p.program.size)) : LabelledWires
      ι γ :=
  ⟨p.program.extend (e ∘ order.symm), p.program.expressionWire (e ∘ order.symm) ∘ order⟩

/-- Its values depend on the old saved wires as specified by the expression family. -/
theorem LabelledWires.nextOrdered_value {ι κ γ : Type*} {m : ℕ} (order : γ ≃ Fin m)
    (p : LabelledWires ι κ) (e : γ → RationalWireExpr (ι ⊕ Fin p.program.size)) (x : ι → ℝ)
      (i : γ) :
    (nextOrdered order p e).value x i = (e i).eval (Sum.elim x (p.program.eval x)) := by
  change Sum.elim x ((p.program.extend (e ∘ order.symm)).eval x)
      (p.program.expressionWire (e ∘ order.symm) (order i)) = _
  rw [TargetRationalProgram.expressionWire_value, Function.comp_apply, Equiv.symm_apply_apply]

/-- The append stage has the original gates and at most the stated cost for each new output. -/
theorem LabelledWires.nextOrdered_size_le {ι κ γ : Type*} {m : ℕ} (order : γ ≃ Fin m)
    (p : LabelledWires ι κ) (e : γ → RationalWireExpr (ι ⊕ Fin p.program.size)) {B : ℕ}
    (h : ∀ i, (e i).gates ≤ B) :
    (nextOrdered order p e).program.size ≤ p.program.size + m * B := by
  unfold nextOrdered
  rw [TargetRationalProgram.extend_size]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin m, B := Finset.sum_le_sum fun _ _ => h _
    _ = _ := by simp

/-- The literal records and denominator conditions are preserved by the new ordering. -/
theorem LabelledWires.nextOrdered_valid {ι κ γ : Type*} {m : ℕ} (order : γ ≃ Fin m)
    (p : LabelledWires ι κ) (e : γ → RationalWireExpr (ι ⊕ Fin p.program.size))
    {D : Set (ι → ℝ)} {B : ℕ} (hp : p.program.Valid D B)
    (he : ∀ i, (e i).Valid ((fun x => Sum.elim x (p.program.eval x)) '' D) B) :
    (nextOrdered order p e).program.Valid D B := p.program.extend_valid _ hp (fun _ => he _)

/-- The new stage stores the computed emitted numerators and denominators. -/
def LabelledWires.nextOrderedLiterals {ι κ γ : Type*} {m : ℕ} (order : γ ≃ Fin m)
    (p : LabelledWires ι κ) (e : γ → RationalWireExpr (ι ⊕ Fin p.program.size))
    (literals : RationalProgramLiterals p.program) :
    RationalProgramLiterals (nextOrdered order p e).program :=
  literals.extend (e ∘ order.symm)

/-- Placing two stages side by side concatenates their literal fields. -/
def LabelledWires.mergeLiterals {ι κ γ : Type*} (p : LabelledWires ι κ) (q : LabelledWires ι γ)
    (first : RationalProgramLiterals p.program) (second : RationalProgramLiterals q.program) :
    RationalProgramLiterals (p.merge q).program :=
  first.append (second.renameVariables Sum.inl)

end Sandwich

