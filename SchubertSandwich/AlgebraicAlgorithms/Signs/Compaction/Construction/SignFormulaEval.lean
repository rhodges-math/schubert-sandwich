import SchubertSandwich.PolynomialSystems.Renegar

/-! # A stack evaluator for sign formula instructions -/

namespace PolynomialSystems

/-- One Boolean instruction for reading a prefix formula in reverse. -/
inductive SignInstruction (atoms : ℕ)
  | literal (value : Bool)
  | read (index : Fin atoms)
  | negate
  | conjoin
  | disjoin

/-- Boolean interpretation of a formula under a table of atomic truth values. -/
def SignFormula.eval {atoms : ℕ} (values : Fin atoms → Bool) :
    SignFormula atoms → Bool
  | .truth b => b
  | .atom i => values i
  | .neg f => !(f.eval values)
  | .conj f g => f.eval values && g.eval values
  | .disj f g => f.eval values || g.eval values

/-- The Boolean interpretation decides the propositional one. -/
theorem SignFormula.eval_eq_true {atoms : ℕ} (values : Fin atoms → Bool)
    (f : SignFormula atoms) :
    f.eval values = true ↔ f.holds (fun i => values i = true) := by
  induction f <;> simp [SignFormula.eval, SignFormula.holds, Bool.eq_false_iff, *]

/-- The prefix encoding has one instruction per node, before widening its fields to bits. -/
def SignFormula.prefixInstructions {atoms : ℕ} : SignFormula atoms → List (SignInstruction atoms)
  | .truth b => [.literal b]
  | .atom i => [.read i]
  | .neg f => .negate :: f.prefixInstructions
  | .conj f g => .conjoin :: (f.prefixInstructions ++ g.prefixInstructions)
  | .disj f g => .disjoin :: (f.prefixInstructions ++ g.prefixInstructions)

/-- Each formula node contributes exactly one instruction. -/
@[simp] theorem SignFormula.prefixInstructions_length {atoms : ℕ} (f : SignFormula atoms) :
    f.prefixInstructions.length = f.size := by
  induction f <;> simp [SignFormula.prefixInstructions, SignFormula.size, *]

/-- Update the Boolean operand stack, rejecting an operator with too few operands. -/
def SignInstruction.step {atoms : ℕ} (values : Fin atoms → Bool) :
    Option (List Bool) → SignInstruction atoms → Option (List Bool)
  | some stack, .literal value => some (value :: stack)
  | some stack, .read index => some (values index :: stack)
  | some (a :: stack), .negate => some ((!a) :: stack)
  | some (a :: b :: stack), .conjoin => some ((a && b) :: stack)
  | some (a :: b :: stack), .disjoin => some ((a || b) :: stack)
  | _, _ => none

/-- Reading the prefix stream backwards pushes exactly the value of the formula. -/
theorem SignFormula.reversePrefix_eval {atoms : ℕ} (values : Fin atoms → Bool)
    (f : SignFormula atoms) (stack : List Bool) :
    f.prefixInstructions.reverse.foldl (SignInstruction.step values) (some stack) =
      some (f.eval values :: stack) := by
  induction f generalizing stack <;>
    simp [SignFormula.prefixInstructions, SignFormula.eval, SignInstruction.step,
      List.reverse_append, List.foldl_append, *]

private def operandDepth (stack : Option (List Bool)) : ℕ := stack.elim 0 List.length

private theorem step_depth_le {atoms : ℕ} (values : Fin atoms → Bool)
    (stack : Option (List Bool)) (instruction : SignInstruction atoms) :
    operandDepth (instruction.step values stack) ≤ operandDepth stack + 1 := by
  cases stack with
  | none => cases instruction <;> simp [SignInstruction.step, operandDepth]
  | some stack =>
    cases stack with
    | nil => cases instruction <;> simp [SignInstruction.step, operandDepth]
    | cons a tail =>
      cases tail <;> cases instruction <;> simp [SignInstruction.step, operandDepth]

private theorem fold_depth_le {atoms : ℕ} (values : Fin atoms → Bool)
    (code : List (SignInstruction atoms)) (stack : Option (List Bool)) :
    operandDepth (code.foldl (SignInstruction.step values) stack) ≤
      operandDepth stack + code.length := by
  induction code generalizing stack with
  | nil => simp
  | cons instruction rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have ht := step_depth_le values stack instruction
    exact (ih _).trans (by omega)

/-- At every stage the Boolean evaluator stores at most one bit per formula node. -/
theorem SignFormula.reversePrefix_stack_le {atoms : ℕ} (values : Fin atoms → Bool)
    (f : SignFormula atoms) (t : ℕ) :
    operandDepth ((f.prefixInstructions.reverse.take t).foldl
      (SignInstruction.step values) (some [])) ≤ f.size := by
  calc
    _ ≤ (f.prefixInstructions.reverse.take t).length := by
      simpa only [operandDepth, Option.elim, List.length_nil, Nat.zero_add] using
        fold_depth_le values (f.prefixInstructions.reverse.take t) (some [])
    _ ≤ f.size := by simp [List.length_take]

end PolynomialSystems
