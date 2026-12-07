import SchubertSandwich.Paper.ConditionalTargetCharts

/-! # Sequential composition of rational straight-line programs -/

noncomputable section

namespace Sandwich

open RealAlgebraicSets

/-- Rename the input wires of an arithmetic gate. -/
def mapArithmeticGate {α β : Type*} (f : α → β) : ArithmeticGate α → ArithmeticGate β
  | .constant c => .constant c
  | .add a b => .add (f a) (f b)
  | .sub a b => .sub (f a) (f b)
  | .mul a b => .mul (f a) (f b)
  | .div a b => .div (f a) (f b)

private def appendedWire {ι : Type*} {a b c : ℕ} (h : a + b = c) :
    (ι ⊕ Fin a) ⊕ Fin b → ι ⊕ Fin c
  | .inl (.inl x) => .inl x
  | .inl (.inr j) => .inr ⟨j.val, by omega⟩
  | .inr j => .inr ⟨a + j.val, by omega⟩

/-- Shift one gate of the second program to its index after the first. -/
def appendedGate {ι : Type*} (p : TargetRationalProgram ι)
    (q : TargetRationalProgram (ι ⊕ Fin p.size)) (i : Fin q.size) :
    ArithmeticGate (ι ⊕ Fin (p.size + i.val)) :=
  mapArithmeticGate (appendedWire (a := p.size) (b := i.val) rfl) (q.gate i)

/-- Run the second program after the first, making the first outputs available as inputs. -/
def TargetRationalProgram.append {ι : Type*} (p : TargetRationalProgram ι)
    (q : TargetRationalProgram (ι ⊕ Fin p.size)) : TargetRationalProgram ι where
  size := p.size + q.size
  gate := Fin.addCases p.gate (appendedGate p q)

/-- The earlier gates have the original indices in the composed program. -/
abbrev TargetRationalProgram.firstGate {ι : Type*} (p : TargetRationalProgram ι)
    (q : TargetRationalProgram (ι ⊕ Fin p.size)) (i : Fin p.size) : Fin (p.append q).size :=
  Fin.castAdd q.size i

/-- The later gates are indexed after the earlier gates. -/
abbrev TargetRationalProgram.lastGate {ι : Type*} (p : TargetRationalProgram ι)
    (q : TargetRationalProgram (ι ⊕ Fin p.size)) (i : Fin q.size) : Fin (p.append q).size :=
  Fin.natAdd p.size i

private theorem firstGate_eq {ι : Type*} (p : TargetRationalProgram ι)
    (q : TargetRationalProgram (ι ⊕ Fin p.size)) (i : Fin p.size) :
    (p.append q).gate (p.firstGate q i) = p.gate i :=
  Fin.addCases_left (m := p.size) (n := q.size)
    (motive := fun j => ArithmeticGate (ι ⊕ Fin j.val))
    (left := p.gate) (right := appendedGate p q) i

private theorem lastGate_eq {ι : Type*} (p : TargetRationalProgram ι)
    (q : TargetRationalProgram (ι ⊕ Fin p.size)) (i : Fin q.size) :
    (p.append q).gate (p.lastGate q i) =
      mapArithmeticGate (appendedWire (a := p.size) (b := i.val) rfl) (q.gate i) :=
  Fin.addCases_right (m := p.size) (n := q.size)
    (motive := fun j => ArithmeticGate (ι ⊕ Fin j.val))
    (left := p.gate) (right := appendedGate p q) i

/-- Perform one arithmetic gate on a wire assignment. -/
def gateValue {α : Type*} (x : α → ℝ) : ArithmeticGate α → ℝ
  | .constant c => c
  | .add a b => x a + x b
  | .sub a b => x a - x b
  | .mul a b => x a * x b
  | .div a b => x a / x b

/-- Reindexing a gate is equivalent to restricting the wire assignment. -/
theorem gateValue_map {α β : Type*} (x : β → ℝ) (f : α → β)
    (g : ArithmeticGate α) :
    gateValue x (mapArithmeticGate f g) = gateValue (x ∘ f) g := by
  cases g <;> rfl

/-- Read a gate using the values already saved by the earlier gates. -/
theorem eval_gateValue {ι : Type*} (p : TargetRationalProgram ι) (x : ι → ℝ)
    (i : Fin p.size) :
    p.eval x i = gateValue (Sum.elim x (fun j : Fin i.val =>
      p.eval x ⟨j.val, j.isLt.trans i.isLt⟩)) (p.gate i) := by
  rw [TargetRationalProgram.eval]
  cases p.gate i <;> rfl

private theorem firstGate_value {ι : Type*} (p : TargetRationalProgram ι)
    (q : TargetRationalProgram (ι ⊕ Fin p.size)) (x : ι → ℝ) (i : Fin p.size) :
    (p.append q).eval x (p.firstGate q i) = p.eval x i := by
  rw [eval_gateValue, eval_gateValue]
  rw [firstGate_eq]
  congr 1
  funext w
  cases w with
  | inl w => rfl
  | inr j =>
    exact firstGate_value p q x ⟨j.val, j.isLt.trans i.isLt⟩
termination_by i.val
decreasing_by exact Fin.isLt _

private theorem lastGate_value {ι : Type*} (p : TargetRationalProgram ι)
    (q : TargetRationalProgram (ι ⊕ Fin p.size)) (x : ι → ℝ) (i : Fin q.size) :
    (p.append q).eval x (p.lastGate q i) = q.eval (Sum.elim x (p.eval x)) i := by
  rw [eval_gateValue, eval_gateValue]
  rw [lastGate_eq, gateValue_map]
  congr 1
  funext w
  rcases w with (w | j) | j
  · rfl
  · exact firstGate_value p q x j
  · exact lastGate_value p q x ⟨j.val, j.isLt.trans i.isLt⟩
termination_by i.val
decreasing_by exact Fin.isLt _

/-- Each published output of a composed program has the corresponding evaluation. -/
theorem TargetRationalProgram.append_eval {ι : Type*} (p : TargetRationalProgram ι)
    (q : TargetRationalProgram (ι ⊕ Fin p.size)) (x : ι → ℝ) :
    (∀ i, (p.append q).eval x (p.firstGate q i) = p.eval x i) ∧
      ∀ i, (p.append q).eval x (p.lastGate q i) = q.eval (Sum.elim x (p.eval x)) i :=
  ⟨firstGate_value p q x, lastGate_value p q x⟩

/-- Positivity of every denominator and the common literal bound are preserved by sequencing. -/
theorem TargetRationalProgram.append_valid {ι : Type*} (p : TargetRationalProgram ι)
    (q : TargetRationalProgram (ι ⊕ Fin p.size)) (D : Set (ι → ℝ)) {B : ℕ}
    (hp : p.Valid D B) (hq : q.Valid ((fun x => Sum.elim x (p.eval x)) '' D) B) :
    (p.append q).Valid D B := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [firstGate_eq]
    have hv := hp j
    cases hg : p.gate j with
    | constant c => rwa [hg] at hv
    | add _ _ => trivial
    | sub _ _ => trivial
    | mul _ _ => trivial
    | div a b =>
      rw [hg] at hv
      intro x hx
      cases b with
      | inl b => exact hv x hx
      | inr b =>
        change 0 < (p.append q).eval x (p.firstGate q ⟨b.val, b.isLt.trans j.isLt⟩)
        rw [firstGate_value]
        exact hv x hx
  · intro j
    rw [lastGate_eq]
    have hv := hq j
    cases hg : q.gate j with
    | constant c => rwa [hg] at hv
    | add _ _ => trivial
    | sub _ _ => trivial
    | mul _ _ => trivial
    | div a b =>
      rw [hg] at hv
      intro x hx
      have hx' : Sum.elim x (p.eval x) ∈ (fun x => Sum.elim x (p.eval x)) '' D :=
        ⟨x, hx, rfl⟩
      rcases b with (b | k) | k
      · exact hv _ hx'
      · change 0 < (p.append q).eval x (p.firstGate q k)
        rw [firstGate_value]
        exact hv _ hx'
      · change 0 < (p.append q).eval x (p.lastGate q ⟨k.val, k.isLt.trans j.isLt⟩)
        rw [lastGate_value]
        exact hv _ hx'

end Sandwich
