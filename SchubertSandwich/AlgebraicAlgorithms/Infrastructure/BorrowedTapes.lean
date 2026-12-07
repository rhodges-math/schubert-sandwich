import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.ConsecutiveTapeBlocks

/-! # Placing retained input registers before private scratch -/

namespace RelativizedClasses

/-- Borrow a fixed list of existing registers and append a fresh consecutive scratch block. -/
def borrowTapes {used localCount globalCount : ℕ} (input : Fin used ↪ Fin globalCount)
    (start : ℕ) (room : start + (localCount - used) ≤ globalCount)
    (before : ∀ i, (input i).val < start) : Fin localCount ↪ Fin globalCount where
  toFun i := if use : i.val < used then input ⟨i.val, use⟩
    else ⟨start + (i.val - used), by have := i.isLt; omega⟩
  inj' := by
    intro i j same
    by_cases left : i.val < used
    · by_cases right : j.val < used
      · simp only [dite_eq_left left, dite_eq_left right] at same
        exact Fin.ext (congrArg (fun k : Fin used => k.val) (input.injective same))
      · simp only [dite_eq_left left, dite_eq_right right] at same
        have h := congrArg Fin.val same
        have low := before ⟨i.val, left⟩
        simp only at h
        omega
    · by_cases right : j.val < used
      · simp only [dite_eq_right left, dite_eq_left right] at same
        have h := congrArg Fin.val same
        have low := before ⟨j.val, right⟩
        simp only at h
        omega
      · simp only [dite_eq_right left, dite_eq_right right] at same
        have h := congrArg Fin.val same
        apply Fin.ext
        simp only at h
        omega

/-- The borrowed part uses its designated source index. -/
theorem borrowTapes_input {used localCount globalCount : ℕ} (input : Fin used ↪ Fin globalCount)
    (start : ℕ) (room : start + (localCount - used) ≤ globalCount)
    (before : ∀ i, (input i).val < start) {i : Fin localCount} (source : i.val < used) :
    borrowTapes input start room before i = input ⟨i.val, source⟩ := by
  change dite (i.val < used) (fun use => input ⟨i.val, use⟩) _ = _
  rw [dite_eq_left source]

/-- The remaining part uses consecutive scratch positions. -/
theorem borrowTapes_scratch {used localCount globalCount : ℕ} (input : Fin used ↪ Fin globalCount)
    (start : ℕ) (room : start + (localCount - used) ≤ globalCount)
    (before : ∀ i, (input i).val < start) {i : Fin localCount} (scratch : used ≤ i.val) :
    (borrowTapes input start room before i).val = start + (i.val - used) := by
  change (dite (i.val < used) (fun use => input ⟨i.val, use⟩) _).val = _
  rw [dite_eq_right (by omega : ¬i.val < used)]

/-- A register outside the borrowed inputs and scratch interval is untouched by the placed phase. -/
theorem borrowTapes_outside {used localCount globalCount : ℕ} (input : Fin used ↪ Fin globalCount)
    (start : ℕ) (room : start + (localCount - used) ≤ globalCount)
    (before : ∀ i, (input i).val < start) (i : Fin globalCount) (original : i ∉ Set.range input)
    (noScratch : i.val < start ∨ start + (localCount - used) ≤ i.val) :
    i ∉ Set.range (borrowTapes input start room before : Fin localCount ↪ Fin globalCount) := by
  rintro ⟨j, same⟩
  by_cases source : j.val < used
  · rw [borrowTapes_input _ _ _ _ source] at same
    exact original ⟨_, same⟩
  · have eq := congrArg Fin.val same
    rw [borrowTapes_scratch _ _ _ _ (by omega : used ≤ j.val)] at eq
    have fit := j.isLt
    omega

end RelativizedClasses
