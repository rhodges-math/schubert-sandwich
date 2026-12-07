import SchubertSandwich.PolynomialSystems.Renegar
import Mathlib.Data.Fin.Tuple.Basic

/-! # Coordinate order when removing the innermost quantifier block -/

namespace PolynomialSystems

/-- A quantified block consists of a quantifier and its number of variables. -/
abbrev RealBlock := RealQuantifier × ℕ

/-- Appending one block adds its width to the total number of quantified variables. -/
theorem quantifiedVariableCount_snoc (blocks : List RealBlock) (block : RealBlock) :
    quantifiedVariableCount (blocks ++ [block]) = quantifiedVariableCount blocks + block.2 := by
  induction blocks with
  | nil =>
    rcases block with ⟨q, k⟩
    simp [quantifiedVariableCount]
  | cons a blocks ih =>
    rcases a with ⟨q, k⟩
    simp only [List.cons_append, quantifiedVariableCount, ih, Nat.add_assoc]

/-- Concatenate a front block and a vector whose last coordinate is free. -/
def frontBlock {a b : ℕ} (left : Fin a → ℝ) (right : Fin (b + 1) → ℝ) :
    Fin (a + b + 1) → ℝ :=
  Fin.append left right ∘ Fin.cast (Nat.add_assoc a b 1)

/-- A low coordinate of the combined point reads from the left block. -/
theorem frontBlock_low {a b : ℕ} (left : Fin a → ℝ) (right : Fin (b + 1) → ℝ)
    {i : Fin (a + b + 1)} (hi : i.val < a) : frontBlock left right i = left ⟨i.val, hi⟩ := by
  unfold frontBlock
  rw [Function.comp_apply, show Fin.cast (Nat.add_assoc a b 1) i =
    Fin.castAdd (b + 1) (⟨i.val, hi⟩ : Fin a) from Fin.ext rfl, Fin.append_left]

/-- A high coordinate of the combined point reads from the remaining coordinates. -/
theorem frontBlock_high {a b : ℕ} (left : Fin a → ℝ) (right : Fin (b + 1) → ℝ)
    {i : Fin (a + b + 1)} (hi : a ≤ i.val) :
    frontBlock left right i = right ⟨i.val - a, by have := i.isLt; omega⟩ := by
  unfold frontBlock
  rw [Function.comp_apply, show Fin.cast (Nat.add_assoc a b 1) i =
    Fin.natAdd a (⟨i.val - a, by have := i.isLt; omega⟩ : Fin (b + 1)) from
      Fin.ext (Nat.add_sub_of_le hi).symm, Fin.append_right]

/-- Insert the last quantified block before the free variable. -/
def insertLastRealBlock {a k : ℕ} (base : Fin (a + 1) → ℝ) (fiber : Fin k → ℝ)
    (i : Fin (a + k + 1)) : ℝ :=
  if h : i.val < a then base ⟨i.val, Nat.lt_succ_of_lt h⟩
  else if h' : i.val < a + k then fiber ⟨i.val - a, by omega⟩
  else base (Fin.last a)

/-- Inserting the last coordinate commutes with joining the front block. -/
theorem frontBlock_insertLast {a b k : ℕ} (left : Fin a → ℝ)
    (base : Fin (b + 1) → ℝ) (fiber : Fin k → ℝ) {i : Fin (a + (b + k) + 1)} :
    frontBlock left (insertLastRealBlock base fiber) i =
      insertLastRealBlock (frontBlock left base) fiber
        (Fin.cast (by rw [Nat.add_assoc a b k]) i) := by
  have hi := i.isLt
  by_cases h : i.val < a
  · have h' : i.val < a + b := h.trans_le (Nat.le_add_right _ _)
    rw [frontBlock_low _ _ h, insertLastRealBlock]
    simp only [Fin.val_cast, dite_eq_left h']
    exact (frontBlock_low left base (i := ⟨i.val, Nat.lt_succ_of_lt h'⟩) h).symm
  · have ha : a ≤ i.val := Nat.le_of_not_gt h
    rw [frontBlock_high _ _ ha]
    by_cases hb : i.val < a + b
    · have hb' : i.val - a < b := by omega
      rw [insertLastRealBlock, dite_eq_left hb', insertLastRealBlock]
      simp only [Fin.val_cast, dite_eq_left hb]
      exact (frontBlock_high left base (i := ⟨i.val, Nat.lt_succ_of_lt hb⟩) ha).symm
    · have hb' : ¬i.val - a < b := by omega
      by_cases hk : i.val < a + b + k
      · have hk' : i.val - a < b + k := by omega
        rw [insertLastRealBlock, dite_eq_right hb', dite_eq_left hk', insertLastRealBlock]
        simp only [Fin.val_cast, dite_eq_right hb, dite_eq_left hk]
        exact congrArg fiber (Fin.ext (Nat.sub_sub _ _ _))
      · have hk' : ¬ i.val - a < b + k := by omega
        rw [insertLastRealBlock, dite_eq_right hb', dite_eq_right hk', insertLastRealBlock]
        simp only [Fin.val_cast, dite_eq_right hb, dite_eq_right hk]
        rw [frontBlock_high _ _ (Nat.le_add_right a b)]
        exact congrArg base (Fin.ext (Nat.add_sub_cancel_left _ _).symm)

end PolynomialSystems
