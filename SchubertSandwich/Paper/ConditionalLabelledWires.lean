import SchubertSandwich.Paper.ConditionalWireExtension
import Mathlib.Data.Fintype.EquivFin

/-! # Output coordinates of rational programs -/

noncomputable section

namespace Sandwich

/-- A rational program with a designated wire for each output label. -/
structure LabelledWires (ι κ : Type*) where
  /-- The shared gates. -/
  program : TargetRationalProgram ι
  /-- The labelled output references. -/
  output : κ → ι ⊕ Fin program.size

namespace LabelledWires

/-- Read the output values of a labelled program. -/
def value {ι κ : Type*} (p : LabelledWires ι κ) (x : ι → ℝ) (i : κ) : ℝ :=
  Sum.elim x (p.program.eval x) (p.output i)

/-- Compile a finite family with a designated wire for each output label. -/
def ofExpr {ι κ : Type*} [Fintype κ] (f : κ → RationalWireExpr ι) : LabelledWires ι κ :=
  let e := Fintype.equivFin κ
  let q := WireBundle.compile (f ∘ e.symm)
  ⟨q.program, q.output ∘ e⟩

/-- Reading a new labelled program gives the original expression at that label. -/
theorem ofExpr_value {ι κ : Type*} [Fintype κ] (f : κ → RationalWireExpr ι)
    (x : ι → ℝ) (i : κ) : (ofExpr f).value x i = (f i).eval x := by
  let e := Fintype.equivFin κ
  change (WireBundle.compile (f ∘ e.symm)).value x (e i) = _
  rw [WireBundle.compile_value, Function.comp_apply, Equiv.symm_apply_apply]

/-- The total cost is at most the number of outputs times the largest expression cost. -/
theorem ofExpr_size_le {ι κ : Type*} [Fintype κ] (f : κ → RationalWireExpr ι) {B : ℕ}
    (h : ∀ i, (f i).gates ≤ B) : (ofExpr f).program.size ≤ Fintype.card κ * B := by
  unfold ofExpr
  rw [WireBundle.compile_size]
  calc
    _ ≤ ∑ _ : Fin (Fintype.card κ), B := Finset.sum_le_sum (fun i _ => h _)
    _ = _ := by simp

/-- Validity of the labelled program follows from validity at every output. -/
theorem ofExpr_valid {ι κ : Type*} [Fintype κ] (f : κ → RationalWireExpr ι)
    {D : Set (ι → ℝ)} {B : ℕ} (h : ∀ i, (f i).Valid D B) : (ofExpr f).program.Valid D B :=
  WireBundle.compile_valid _ fun _ => h _

/-- Place two programs on the same input side by side, retaining both sets of labels. -/
def merge {ι κ γ : Type*} (p : LabelledWires ι κ) (q : LabelledWires ι γ) :
    LabelledWires ι (κ ⊕ γ) :=
  let q' := q.program.renameVariables (Sum.inl : ι → ι ⊕ Fin p.program.size)
  ⟨p.program.append q', Sum.elim (Sum.map id (p.program.firstGate q') ∘ p.output)
    (Sum.map id (p.program.lastGate q') ∘ q.output)⟩

/-- Merging adds exactly the gate counts. -/
theorem merge_size {ι κ γ : Type*} (p : LabelledWires ι κ) (q : LabelledWires ι γ) :
    (p.merge q).program.size = p.program.size + q.program.size := rfl

/-- Merging keeps both computations at their labelled outputs. -/
theorem merge_value {ι κ γ : Type*} (p : LabelledWires ι κ) (q : LabelledWires ι γ)
    (x : ι → ℝ) (i : κ ⊕ γ) : (p.merge q).value x i = Sum.elim (p.value x) (q.value x) i := by
  let q' := q.program.renameVariables (Sum.inl : ι → ι ⊕ Fin p.program.size)
  cases i with
  | inl i =>
    change Sum.elim x ((p.program.append q').eval x)
        (Sum.map id (p.program.firstGate q') (p.output i)) =
      Sum.elim x (p.program.eval x) (p.output i)
    cases p.output i with
    | inl _ => rfl
    | inr j => exact (p.program.append_eval q' x).1 j
  | inr i =>
    change Sum.elim x ((p.program.append q').eval x)
        (Sum.map id (p.program.lastGate q') (q.output i)) =
      Sum.elim x (q.program.eval x) (q.output i)
    cases q.output i with
    | inl _ => rfl
    | inr j =>
      exact ((p.program.append_eval q' x).2 j).trans
        (q.program.eval_renameVariables Sum.inl (Sum.elim x (p.program.eval x)) j)

/-- Merging valid programs preserves the common domain and literal bound. -/
theorem merge_valid {ι κ γ : Type*} (p : LabelledWires ι κ) (q : LabelledWires ι γ)
    {D : Set (ι → ℝ)} {B : ℕ} (hp : p.program.Valid D B) (hq : q.program.Valid D B) :
    (p.merge q).program.Valid D B := by
  apply p.program.append_valid _ D hp
  apply q.program.valid_renameVariables Sum.inl hq
  rintro _ ⟨x, hx, rfl⟩
  exact hx

/-- Append new expressions while using each earlier output via its wire reference. -/
def next {ι κ γ : Type*} [Fintype γ] (p : LabelledWires ι κ)
    (f : γ → RationalWireExpr (ι ⊕ Fin p.program.size)) : LabelledWires ι γ :=
  let e := Fintype.equivFin γ
  ⟨p.program.extend (f ∘ e.symm), p.program.expressionWire (f ∘ e.symm) ∘ e⟩

/-- The appended gates evaluate the expressions on the saved wires. -/
theorem next_value {ι κ γ : Type*} [Fintype γ] (p : LabelledWires ι κ)
    (f : γ → RationalWireExpr (ι ⊕ Fin p.program.size)) (x : ι → ℝ) (i : γ) :
    (p.next f).value x i = (f i).eval (Sum.elim x (p.program.eval x)) := by
  let e := Fintype.equivFin γ
  change Sum.elim x ((p.program.extend (f ∘ e.symm)).eval x)
    (p.program.expressionWire (f ∘ e.symm) (e i)) = _
  rw [TargetRationalProgram.expressionWire_value, Function.comp_apply, Equiv.symm_apply_apply]

/-- The size increase is bounded by the number of new outputs times the maximum cost. -/
theorem next_size_le {ι κ γ : Type*} [Fintype γ] (p : LabelledWires ι κ)
    (f : γ → RationalWireExpr (ι ⊕ Fin p.program.size)) {B : ℕ} (h : ∀ i, (f i).gates ≤ B) :
    (p.next f).program.size ≤ p.program.size + Fintype.card γ * B := by
  unfold next
  rw [TargetRationalProgram.extend_size]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _ : Fin (Fintype.card γ), B := Finset.sum_le_sum (fun i _ => h _)
    _ = _ := by simp

/-- Appending valid expressions preserves the common literal and denominator conditions. -/
theorem next_valid {ι κ γ : Type*} [Fintype γ] (p : LabelledWires ι κ)
    (f : γ → RationalWireExpr (ι ⊕ Fin p.program.size)) {D : Set (ι → ℝ)} {B : ℕ}
    (hp : p.program.Valid D B)
    (hf : ∀ i, (f i).Valid ((fun x => Sum.elim x (p.program.eval x)) '' D) B) :
    (p.next f).program.Valid D B :=
  p.program.extend_valid _ hp fun _ => hf _

end LabelledWires

end Sandwich
