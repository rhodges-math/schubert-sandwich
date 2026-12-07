import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Carry.Packing
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ScheduleRouting

/-! # Read either of two equally sized packed input records -/

namespace RelativizedClasses

/-- The first record starts at the first literal address. -/
theorem bitSource_carryInputs_first {width : ℕ} (left right : Fin width → Bool) (bit : Fin width) :
    (bitSource (2 * width)).contents (carryInputs left right) 0 bit.val = left bit := by
  let i : Fin (2 * width) := ⟨bit.val, by have h := bit.isLt; omega⟩
  change (bitSource (2 * width)).contents (carryInputs left right) 0 i.val = left bit
  rw [bitSource_contents]
  change (if h : bit.val < width then left ⟨bit.val, h⟩ else right ⟨bit.val - width, by omega⟩) = _
  rw [dite_eq_left bit.isLt]

/-- The second record starts exactly one record width later. -/
theorem bitSource_carryInputs_second {width : ℕ} (left right : Fin width → Bool) (bit : Fin width) :
    (bitSource (2 * width)).contents (carryInputs left right) 0 (width + bit.val) = right bit := by
  let i : Fin (2 * width) := ⟨width + bit.val, by have h := bit.isLt; omega⟩
  change (bitSource (2 * width)).contents (carryInputs left right) 0 i.val = right bit
  rw [bitSource_contents]
  change (if h : width + bit.val < width then left ⟨width + bit.val, h⟩
    else right ⟨width + bit.val - width, by omega⟩) = _
  rw [dite_eq_right (by omega)]
  exact congrArg right (Fin.ext (Nat.add_sub_cancel_left _ _))

end RelativizedClasses
