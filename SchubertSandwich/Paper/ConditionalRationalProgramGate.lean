import SchubertSandwich.Paper.ConditionalRationalProgramAppend

/-! # Adding a single gate to an existing rational program -/

noncomputable section

namespace Sandwich

open RealAlgebraicSets

/-- The one-gate program for a single arithmetic operation. -/
def onlyGate {ι : Type*} (g : ArithmeticGate ι) : TargetRationalProgram ι where
  size := 1
  gate _ := mapArithmeticGate Sum.inl g

/-- Add one gate reading the original input and the previously published output values. -/
def TargetRationalProgram.push {ι : Type*} (p : TargetRationalProgram ι)
    (g : ArithmeticGate (ι ⊕ Fin p.size)) : TargetRationalProgram ι :=
  p.append (onlyGate g)

/-- The new output is the very last wire. -/
abbrev TargetRationalProgram.newWire {ι : Type*} (p : TargetRationalProgram ι)
    (g : ArithmeticGate (ι ⊕ Fin p.size)) : Fin (p.push g).size :=
  p.lastGate (onlyGate g) ⟨0, Nat.zero_lt_one⟩

/-- The new gate performs its arithmetic operation on the published input values. -/
theorem TargetRationalProgram.push_newWire {ι : Type*} (p : TargetRationalProgram ι)
    (g : ArithmeticGate (ι ⊕ Fin p.size)) (x : ι → ℝ) :
    let w := Sum.elim x (p.eval x)
    (p.push g).eval x (p.newWire g) = match g with
      | .constant c => c
      | .add a b => w a + w b
      | .sub a b => w a - w b
      | .mul a b => w a * w b
      | .div a b => w a / w b := by
  change (p.append (onlyGate g)).eval x (p.lastGate (onlyGate g) ⟨0, Nat.zero_lt_one⟩) = _
  rw [(p.append_eval (onlyGate g) x).2, TargetRationalProgram.eval]
  cases g <;> rfl

/-- A new arithmetic gate preserves validity if its own literal or denominator meets the bound. -/
theorem TargetRationalProgram.push_valid {ι : Type*} (p : TargetRationalProgram ι)
    (g : ArithmeticGate (ι ⊕ Fin p.size)) {D : Set (ι → ℝ)} {B : ℕ}
    (hp : p.Valid D B)
    (hg : match g with
      | .constant c => ∃ q : ℚ, c = q ∧ q.num.natAbs.size + q.den.size ≤ B
      | .div _ b => ∀ x ∈ D, 0 < Sum.elim x (p.eval x) b
      | _ => True) :
    (p.push g).Valid D B := by
  apply p.append_valid (onlyGate g) D hp
  intro j
  cases g with
  | constant _ => exact hg
  | add _ _ => trivial
  | sub _ _ => trivial
  | mul _ _ => trivial
  | div a b =>
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hg x hx

end Sandwich
