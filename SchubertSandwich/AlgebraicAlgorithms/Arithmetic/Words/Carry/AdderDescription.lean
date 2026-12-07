import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Carry.AdderGateBounds
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Carry.AdderPackedAddresses
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.AdderCorrect

/-! # Binary shape and address records for the carry adder -/

namespace RelativizedClasses

open Complexity

/-- One more low zero multiplies a positive binary number's value by two. -/
private theorem bits_twice (value : ℕ) (positive : 0 < value) :
    (2 * value).bits = false :: value.bits := by
  rw [show 2 * value = Nat.bit false value from (Nat.bit_val false value).symm]
  exact Nat.bits_append_bit _ _ (fun hz => (Nat.ne_of_gt positive hz).elim)

/-- A positive value shifted left is emitted by preceding its bits with low zeros. -/
theorem bits_mul_radix (value shift : ℕ) (positive : 0 < value) :
    (2 ^ shift * value).bits = List.replicate shift false ++ value.bits := by
  induction shift with
  | zero => simp
  | succ shift ih =>
    rw [pow_succ, mul_right_comm, Nat.mul_comm (2 ^ shift * value) 2]
    rw [bits_twice _ (Nat.mul_pos (Nat.pow_pos (by decide)) positive), ih,
      List.replicate_succ, List.cons_append]

end RelativizedClasses
