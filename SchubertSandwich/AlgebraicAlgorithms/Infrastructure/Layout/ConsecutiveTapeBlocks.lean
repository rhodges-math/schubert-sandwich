import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Set.Lattice.Image

/-! # Consecutive fixed tape blocks -/

namespace RelativizedClasses

/-- Place a finite local index in a consecutive range of physical work tapes. -/
def tapeSlice (start count total : ℕ) (room : start + count ≤ total) : Fin count ↪ Fin total where
  toFun i := ⟨start + i.val, lt_of_lt_of_le (Nat.add_lt_add_left i.isLt start) room⟩
  inj' := by
    intro i j same
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val same)

/-- The absolute register index is the subframe offset plus its local index. -/
@[simp] theorem tapeSlice_val (start count total : ℕ) (room : start + count ≤ total)
    (i : Fin count) : (tapeSlice start count total room i).val = start + i.val := rfl

/-- A physical tape lies in the slice precisely when its index lies in the half-open range. -/
theorem mem_tapeSlice {start count total : ℕ} (room : start + count ≤ total) (j : Fin total) :
    j ∈ Set.range (tapeSlice start count total room) ↔ start ≤ j.val ∧ j.val < start + count := by
  constructor
  · rintro ⟨i, rfl⟩
    simp only [tapeSlice_val]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩
  · rintro ⟨before, after⟩
    let i : Fin count := ⟨j.val - start, by omega⟩
    refine ⟨i, Fin.ext ?_⟩
    rw [tapeSlice_val]
    change start + (j.val - start) = j.val
    omega

/-- Place two named registers on two distinct physical tapes. -/
def registerPair {n : ℕ} (left right : Fin n) (different : left ≠ right) : Fin 2 ↪ Fin n where
  toFun i := if i = 0 then left else right
  inj' := by
    intro i j same
    fin_cases i <;> fin_cases j <;> simp_all

/-- The first slot of a register pair selects the left register. -/
@[simp]
private theorem registerPair_atZero {n : ℕ} (left right : Fin n) (different : left ≠ right) :
    registerPair left right different 0 = left := rfl

/-- The second slot of a register pair selects the right register. -/
@[simp] private theorem registerPair_atOne {n : ℕ} (left right : Fin n) (different : left ≠ right) :
    registerPair left right different 1 = right := rfl

/-- The two named registers are exactly the range of their small embedding. -/
theorem mem_registerPair {n : ℕ} {left right : Fin n} (different : left ≠ right) (x : Fin n) :
    x ∈ Set.range (registerPair left right different) ↔ x = left ∨ x = right := by
  constructor
  · rintro ⟨i, e⟩
    fin_cases i
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

end RelativizedClasses
