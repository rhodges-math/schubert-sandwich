import SchubertSandwich.Paper.ConditionalWireBundle

/-! # Saving expression outputs for subsequent stages -/

noncomputable section

namespace Sandwich

namespace TargetRationalProgram

/-- Append a bundle of expressions which may refer to saved outputs. -/
abbrev extend {ι : Type*} {k : ℕ} (p : TargetRationalProgram ι)
    (e : Fin k → RationalWireExpr (ι ⊕ Fin p.size)) : TargetRationalProgram ι :=
  p.append (WireBundle.compile e).program

/-- Translate an existing wire to the larger program. -/
def keepWire {ι : Type*} {k : ℕ} (p : TargetRationalProgram ι)
    (e : Fin k → RationalWireExpr (ι ⊕ Fin p.size)) : ι ⊕ Fin p.size → ι ⊕ Fin (p.extend e).size :=
  Sum.map id (p.firstGate (WireBundle.compile e).program)

/-- Read a saved expression output, which may also be an original or earlier wire. -/
def expressionWire {ι : Type*} {k : ℕ} (p : TargetRationalProgram ι)
    (e : Fin k → RationalWireExpr (ι ⊕ Fin p.size)) (i : Fin k) : ι ⊕ Fin (p.extend e).size :=
  match (WireBundle.compile e).output i with
  | .inl w => p.keepWire e w
  | .inr j => .inr (p.lastGate (WireBundle.compile e).program j)

/-- The extension pays for each output expression once. -/
theorem extend_size {ι : Type*} {k : ℕ} (p : TargetRationalProgram ι)
    (e : Fin k → RationalWireExpr (ι ⊕ Fin p.size)) :
    (p.extend e).size = p.size + ∑ i, (e i).gates := by
  change p.size + (WireBundle.compile e).program.size = _
  rw [WireBundle.compile_size]

/-- Extending a program preserves all prior wire values. -/
theorem keepWire_value {ι : Type*} {k : ℕ} (p : TargetRationalProgram ι)
    (e : Fin k → RationalWireExpr (ι ⊕ Fin p.size)) (x : ι → ℝ) (w : ι ⊕ Fin p.size) :
    Sum.elim x ((p.extend e).eval x) (p.keepWire e w) = Sum.elim x (p.eval x) w := by
  cases w with
  | inl _ => rfl
  | inr j => exact (p.append_eval (WireBundle.compile e).program x).1 j

/-- Each extension output reads the intended expression on the earlier wires. -/
theorem expressionWire_value {ι : Type*} {k : ℕ} (p : TargetRationalProgram ι)
    (e : Fin k → RationalWireExpr (ι ⊕ Fin p.size)) (x : ι → ℝ) (i : Fin k) :
    Sum.elim x ((p.extend e).eval x) (p.expressionWire e i) =
      (e i).eval (Sum.elim x (p.eval x)) := by
  rw [← WireBundle.compile_value e (Sum.elim x (p.eval x)) i]
  unfold expressionWire WireBundle.value
  cases (WireBundle.compile e).output i with
  | inl w => exact p.keepWire_value e x w
  | inr j => exact (p.append_eval (WireBundle.compile e).program x).2 j

/-- The extension uses validity on the assignments produced by the earlier program. -/
theorem extend_valid {ι : Type*} {k : ℕ} (p : TargetRationalProgram ι)
    (e : Fin k → RationalWireExpr (ι ⊕ Fin p.size)) {D : Set (ι → ℝ)} {B : ℕ}
    (hp : p.Valid D B) (he : ∀ i, (e i).Valid ((fun x => Sum.elim x (p.eval x)) '' D) B) :
    (p.extend e).Valid D B :=
  p.append_valid (WireBundle.compile e).program D hp (WireBundle.compile_valid e he)

end TargetRationalProgram

end Sandwich
