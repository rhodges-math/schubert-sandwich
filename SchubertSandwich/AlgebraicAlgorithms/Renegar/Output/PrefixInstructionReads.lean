import SchubertSandwich.PolynomialSystems.DecoderEncoding.QELiteralAddressSyntax
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Construction.SignFormulaEval

/-! # The literal Boolean syntax is the executable instruction stream -/

namespace PolynomialSystems

/-- The node tag gives the stack operation and the second field gives its atom index. -/
def SignInstruction.node {atoms : ℕ} : SignInstruction atoms → ℕ × ℕ
  | .literal b => (if b then 1 else 0, 0)
  | .read i => (2, i.val)
  | .negate => (3, 0)
  | .conjoin => (4, 0)
  | .disjoin => (5, 0)

/-- The node at a prefix address is the node of the instruction at that address. -/
theorem SignFormula.prefixNodeAt_instruction {atoms : ℕ} (f : SignFormula atoms) (i : ℕ) :
    f.prefixNodeAt i = (f.prefixInstructions[i]?).map SignInstruction.node := by
  induction f generalizing i with
  | truth v => cases i <;> rfl
  | atom a => cases i <;> rfl
  | neg f ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i
  | conj f g ihf ihg | disj f g ihf ihg =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [SignFormula.prefixNodeAt, SignFormula.prefixInstructions, List.getElem?_cons_succ]
      by_cases h : i < f.size
      · rw [ite_eq_left h, List.getElem?_append_left (by simpa only
        [SignFormula.prefixInstructions_length] using h)]
        exact ihf i
      · rw [ite_eq_right h, List.getElem?_append_right (by
          rw [SignFormula.prefixInstructions_length]
          omega), SignFormula.prefixInstructions_length]
        exact ihg (i - f.size)

private theorem SignInstruction.fold_none {atoms : ℕ} (values : Fin atoms → Bool)
    (code : List (SignInstruction atoms)) :
    code.foldl (SignInstruction.step values) none = none := by
  induction code with
  | nil => rfl
  | cons head tail ih => cases head <;> exact ih

/-- Every prefix of the reverse stream is executable whenever the complete formula is. -/
theorem SignFormula.reversePrefix_stack_exists {atoms : ℕ} (values : Fin atoms → Bool)
    (f : SignFormula atoms) (t : ℕ) :
    ∃ stack : List Bool, (f.prefixInstructions.reverse.take t).foldl
      (SignInstruction.step values) (some []) = some stack := by
  cases h : (f.prefixInstructions.reverse.take t).foldl (SignInstruction.step values) (some []) with
  | some stack => exact ⟨stack, rfl⟩
  | none =>
    have whole := f.reversePrefix_eval values []
    have split := List.take_append_drop t f.prefixInstructions.reverse
    rw [← split, List.foldl_append, h, SignInstruction.fold_none] at whole
    cases whole

end PolynomialSystems
