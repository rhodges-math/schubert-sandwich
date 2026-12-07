import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.CarriedRegisters

/-! # Consecutive records of possibly different widths -/

namespace RelativizedClasses

/-- The first packed record uses its original addresses. -/
theorem bitSource_append_first {m n : ℕ} (left : Fin m → Bool) (right : Fin n → Bool) (i : Fin m) :
    (bitSource (m + n)).contents ((bitSource m).carryInputs left right) 0 i.val = left i := by
  let j : Fin (m + n) := i.castLE (Nat.le_add_right _ _)
  change (bitSource (m + n)).contents ((bitSource m).carryInputs left right) 0 j.val = _
  rw [bitSource_contents, LayerSchedule.carryInputs, dite_eq_left (show j.val < m from i.isLt)]
  exact bitSource_contents left i

/-- The second packed record starts just after the first record's length. -/
theorem bitSource_append_second {m n : ℕ} (left : Fin m → Bool) (right : Fin n → Bool) (i : Fin n) :
    (bitSource (m + n)).contents ((bitSource m).carryInputs left right) 0 (m + i.val)
      = right i := by
  let j : Fin (m + n) := ⟨m + i.val, Nat.add_lt_add_left i.isLt m⟩
  change (bitSource (m + n)).contents ((bitSource m).carryInputs left right) 0 j.val = _
  rw [bitSource_contents, LayerSchedule.carryInputs, dite_eq_right (show ¬ j.val < m by
    change ¬ m + i.val < m; omega)]
  exact congrArg right (Fin.ext (Nat.add_sub_cancel_left m i.val))

end RelativizedClasses
