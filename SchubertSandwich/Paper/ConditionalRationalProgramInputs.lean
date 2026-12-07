import SchubertSandwich.Paper.ConditionalRationalProgramAppend

/-! # Reusing a program on a renamed set of input wires -/

namespace Sandwich

open RealAlgebraicSets

/-- Rename the original coordinates while keeping all saved gate references unchanged. -/
abbrev TargetRationalProgram.renameVariables {ι κ : Type*} (p : TargetRationalProgram ι)
    (f : ι → κ) : TargetRationalProgram κ where
  size := p.size
  gate i := mapArithmeticGate (Sum.map f id) (p.gate i)

/-- Evaluation of a renamed program restricts the new assignment along the variable map. -/
theorem TargetRationalProgram.eval_renameVariables {ι κ : Type*} (p : TargetRationalProgram ι)
    (f : ι → κ) (x : κ → ℝ) (i : Fin p.size) :
    (p.renameVariables f).eval x i = p.eval (x ∘ f) i := by
  let read (w : ι ⊕ Fin i.val) := Sum.elim (x ∘ f)
    (fun j : Fin i.val => p.eval (x ∘ f) ⟨j.val, j.isLt.trans i.isLt⟩) w
  let read' (w : κ ⊕ Fin i.val) := Sum.elim x
    (fun j : Fin i.val => (p.renameVariables f).eval x ⟨j.val, j.isLt.trans i.isLt⟩) w
  have he (w : ι ⊕ Fin i.val) : read' (Sum.map f id w) = read w := by
    cases w with
    | inl w => rfl
    | inr j => exact eval_renameVariables p f x ⟨j.val, j.isLt.trans i.isLt⟩
  conv_lhs => rw [eval_gateValue]
  conv_rhs => rw [eval_gateValue]
  change gateValue read' (mapArithmeticGate (Sum.map f id) (p.gate i)) = gateValue read (p.gate i)
  rw [gateValue_map]
  congr 1
  funext w
  exact he w
termination_by i.val
decreasing_by exact Fin.isLt _

/-- Renaming inputs preserves literal bounds and positivity of all denominator wires. -/
theorem TargetRationalProgram.valid_renameVariables {ι κ : Type*} (p : TargetRationalProgram ι)
    (f : ι → κ) {D : Set (ι → ℝ)} {D' : Set (κ → ℝ)} {B : ℕ}
    (h : p.Valid D B) (hf : ∀ x ∈ D', x ∘ f ∈ D) :
    (p.renameVariables f).Valid D' B := by
  intro i
  have hi := h i
  cases hg : p.gate i with
  | constant c =>
    simp only [hg, mapArithmeticGate]
    rwa [hg] at hi
  | add a b => simp [hg, mapArithmeticGate]
  | sub a b => simp [hg, mapArithmeticGate]
  | mul a b => simp [hg, mapArithmeticGate]
  | div a b =>
    rw [hg] at hi
    simp only [hg, mapArithmeticGate]
    intro x hx
    cases b with
    | inl j => exact hi (x ∘ f) (hf x hx)
    | inr j =>
      change 0 < (p.renameVariables f).eval x ⟨j.val, j.isLt.trans i.isLt⟩
      rw [TargetRationalProgram.eval_renameVariables]
      exact hi (x ∘ f) (hf x hx)

end Sandwich
