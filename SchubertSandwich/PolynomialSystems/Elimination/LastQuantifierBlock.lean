import SchubertSandwich.PolynomialSystems.Elimination.BlockCoordinates

/-! # Removing the last block of a quantified prefix -/

namespace PolynomialSystems

/-- Move the last quantifier into the body of the remaining prefix, keeping
the free coordinate last. -/
theorem quantifyRealBlocks_snoc (blocks : List RealBlock) (block : RealBlock)
    (body : (Fin (quantifiedVariableCount (blocks ++ [block]) + 1) → ℝ) → Prop) (x : ℝ) :
    quantifyRealBlocks (blocks ++ [block]) body x =
      quantifyRealBlocks blocks (fun base => block.1.holds fun fiber =>
        body (insertLastRealBlock base fiber ∘ Fin.cast
          (congrArg (· + 1) (quantifiedVariableCount_snoc blocks block)))) x := by
  induction blocks with
  | nil =>
    rcases block with ⟨q, k⟩
    change q.holds (fun fiber : Fin k → ℝ => body (frontBlock (b := 0) fiber (fun _ => x))) =
      q.holds (fun fiber : Fin k → ℝ => body (insertLastRealBlock (fun _ => x) fiber ∘ Fin.cast _))
    congr 1
    funext fiber
    congr 1
    funext i
    let j : Fin (k + 0 + 1) := i
    change frontBlock (b := 0) fiber (fun _ => x) j =
      insertLastRealBlock (a := 0) (fun _ => x) fiber (Fin.cast (by rw [Nat.zero_add,
        Nat.add_zero]) j)
    by_cases h : j.val < k
    · rw [frontBlock_low (b := 0) fiber (fun _ => x) (i := j) h]
      simp only [insertLastRealBlock, Fin.val_cast, Nat.not_lt_zero, dite_false,
        Nat.zero_add, dite_eq_left h, Nat.sub_zero]
    · rw [frontBlock_high (b := 0) fiber (fun _ => x) (i := j) (Nat.le_of_not_gt h)]
      simp only [insertLastRealBlock, Fin.val_cast, Nat.not_lt_zero, dite_false,
        Nat.zero_add, dite_eq_right h]
  | cons first blocks ih =>
    rcases first with ⟨q, a⟩
    change q.holds (fun left : Fin a → ℝ => quantifyRealBlocks (blocks ++ [block])
      (fun rest => body (frontBlock left rest)) x) =
      q.holds (fun left : Fin a → ℝ => quantifyRealBlocks blocks
        (fun base => block.1.holds fun fiber => body
          (insertLastRealBlock (frontBlock left base) fiber ∘ Fin.cast _)) x)
    congr 1
    funext left
    rw [ih]
    congr 1
    funext base
    congr 1
    funext fiber
    congr 1
    funext i
    let j : Fin (a + (quantifiedVariableCount blocks + block.2) + 1) :=
      Fin.cast (congrArg (fun c => a + c + 1) (quantifiedVariableCount_snoc blocks block)) i
    change frontBlock left (insertLastRealBlock base fiber ∘ Fin.cast
      (congrArg (· + 1) (quantifiedVariableCount_snoc blocks block))) i =
      insertLastRealBlock (frontBlock left base) fiber
        (Fin.cast (congrArg (· + 1) (Nat.add_assoc a (quantifiedVariableCount blocks)
          block.2).symm) j)
    by_cases h : i.val < a
    · rw [frontBlock_low _ _ h, insertLastRealBlock]
      have h' : i.val < a + quantifiedVariableCount blocks := h.trans_le (Nat.le_add_right _ _)
      simp only [Fin.val_cast, show j.val = i.val from rfl, dite_eq_left h']
      exact (frontBlock_low left base (i := ⟨i.val, Nat.lt_succ_of_lt h'⟩) h).symm
    · have h' : a ≤ i.val := Nat.le_of_not_gt h
      rw [frontBlock_high _ _ h', Function.comp_apply]
      have h'' : a ≤ j.val := h'
      calc
        _ = frontBlock left (insertLastRealBlock base fiber) j := by
          rw [frontBlock_high _ _ h'']
          rfl
        _ = _ := frontBlock_insertLast left base fiber

end PolynomialSystems
