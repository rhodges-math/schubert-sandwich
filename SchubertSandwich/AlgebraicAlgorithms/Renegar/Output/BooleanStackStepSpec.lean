import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.BooleanStackStep

/-! # Relate one padded physical transition to the mathematical operand stack -/

namespace RelativizedClasses

open PolynomialSystems

private theorem qeBooleanStackStepBits_stack {capacity : ℕ} (stack : ℕ → Bool) (tag : ℕ) (b : Bool)
    (i : ℕ) (hi : i < capacity) :
    (qeBooleanStackStepFrame capacity).contents (qeBooleanStackStepBits stack tag b) 0 i
      = stack i := by
  have he : i < (qeBooleanStackStepFrame capacity).literalCount := hi.trans_le
    (Nat.le_add_right _ _)
  rw [LayerSchedule.contents, dite_eq_left he]
  exact ite_eq_left hi

private theorem qeBooleanStackStepBits_value {capacity : ℕ} (stack : ℕ → Bool) (tag : ℕ)
    (b : Bool) :
    (qeBooleanStackStepFrame capacity).contents (qeBooleanStackStepBits stack tag b) 0
      (capacity + 3) = b := by
  have hi : capacity + 3 < (qeBooleanStackStepFrame capacity).literalCount := by
    change capacity + 3 < capacity + 4
    omega
  rw [LayerSchedule.contents, dite_eq_left hi]
  simp only [qeBooleanStackStepBits, show ¬ capacity + 3 < capacity by omega, lt_irrefl, ite_false]

private theorem qeBooleanStackInstructionTag_lt {atoms : ℕ} (inst : SignInstruction atoms)
    : inst.node.1 < 8 := by
  cases inst with
  | literal b => cases b <;> simp [SignInstruction.node]
  | read _ | negate | conjoin | disjoin => simp [SignInstruction.node]

/-- The top uses the opcode's Boolean operation. Other slots are shifted or copied. -/
private def qeBooleanStackNextValue (capacity slot tag : ℕ) (stack : ℕ → Bool) (value
    : Bool) : Bool :=
  if slot = 0 then
    if tag = 1 then true
    else if tag = 2 then value
    else if tag = 3 then !stack 0
    else if tag = 4 then stack 0 && stack 1
    else if tag = 5 then stack 0 || stack 1
    else false
  else if tag < 3 then stack (slot - 1)
  else if tag = 3 then stack slot
  else if tag < 6 ∧ slot + 1 < capacity then stack (slot + 1)
  else false

private theorem qeBooleanStackStepSchedule_value {capacity : ℕ} (hCap : 2 ≤ capacity)
    (stack : ℕ → Bool) (tag : Fin 8) (value : Bool) (slot : Fin capacity) :
    let S := qeBooleanStackStepSchedule capacity
    let input := qeBooleanStackStepBits stack tag.val value
    S.contents input S.depth slot.val = qeBooleanStackNextValue capacity slot.val tag.val
      stack value := by
  intro S input
  refine (qeBooleanStackStepSchedule_read stack tag value slot).trans ?_
  have hRead (k : ℕ) (hk : k < capacity) :
      (qeBooleanStackStepFrame capacity).contents input 0 k = stack k :=
    qeBooleanStackStepBits_stack stack tag.val value k hk
  have hZ := hRead 0 (by omega)
  have hO := hRead 1 (by omega)
  have hV : (qeBooleanStackStepFrame capacity).contents input 0 (capacity + 3) = value :=
    qeBooleanStackStepBits_value stack tag.val value
  unfold qeBooleanStackAlternative qeBooleanStackNextValue
  by_cases hSlot : slot.val = 0
  · rw [ite_eq_left hSlot, ite_eq_left hSlot]
    split_ifs <;> simp only [AddressedGate.eval]
    · exact hV
    · exact congrArg (fun b => !b) hZ
    · exact congrArg₂ (fun a b => a && b) hZ hO
    · exact congrArg₂ (fun a b => a || b) hZ hO
  · rw [ite_eq_right hSlot, ite_eq_right hSlot]
    split_ifs with hFirst hSame hNext
    · exact hRead _ ((Nat.sub_le _ _).trans_lt slot.isLt)
    · exact hRead _ slot.isLt
    · exact hRead _ hNext.2
    · rfl

/-- The same transition is exact at every padded slot, including entries below an empty tail. -/
theorem qeBooleanStackStepSchedule_step {atoms capacity : ℕ} (hCap : 2 ≤ capacity)
    (values : Fin atoms → Bool) (inst : SignInstruction atoms) (readValue : Bool)
    (hValue : ∀ i, inst = .read i → readValue = values i)
    (before after : List Bool) (hBefore : before.length ≤ capacity)
    (hStep : inst.step values (some before) = some after) (slot : Fin capacity) :
    let S := qeBooleanStackStepSchedule capacity
    let args := qeBooleanStackStepBits (fun k => before.getD k false) inst.node.1 readValue
    S.contents args S.depth slot.val = after.getD slot.val false := by
  intro S args
  let tag : Fin 8 := ⟨inst.node.1, qeBooleanStackInstructionTag_lt inst⟩
  let old (k : ℕ) := before.getD k false
  refine (qeBooleanStackStepSchedule_value hCap old tag readValue slot).trans ?_
  have hBin : (if slot.val + 1 < capacity then old (slot.val + 1) else false) = old
    (slot.val + 1) := by
    by_cases h : slot.val + 1 < capacity
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact (List.getD_eq_default _ _ (hBefore.trans (Nat.le_of_not_gt h))).symm
  have hPush (b : Bool) : (b :: before).getD slot.val false =
      if slot.val = 0 then b else old (slot.val - 1) := by
    cases hs : slot.val with
    | zero => rfl
    | succ k => rfl
  cases inst with
  | literal b =>
    have ht : after = b :: before := (Option.some.inj hStep).symm
    rw [ht, hPush]
    cases b <;> simp [tag, SignInstruction.node, qeBooleanStackNextValue]
  | read i =>
    have ht : after = values i :: before := (Option.some.inj hStep).symm
    rw [ht, hPush]
    simp [tag, SignInstruction.node, qeBooleanStackNextValue, hValue i rfl]
  | negate =>
    cases before with
    | nil => cases hStep
    | cons a tail =>
      have ht : after = (!a) :: tail := (Option.some.inj hStep).symm
      rw [ht]
      cases slot.val <;> simp [tag, SignInstruction.node, qeBooleanStackNextValue, old]
  | conjoin | disjoin =>
    cases before with
    | nil => cases hStep
    | cons a tail =>
      cases tail with
      | nil => cases hStep
      | cons b rest =>
        simp only [SignInstruction.step, Option.some.injEq] at hStep
        rw [← hStep]
        cases h : slot.val with
        | zero =>
          simp [tag, SignInstruction.node, qeBooleanStackNextValue, old]
        | succ k =>
          simpa [tag, SignInstruction.node, qeBooleanStackNextValue, h, old] using hBin

end RelativizedClasses
