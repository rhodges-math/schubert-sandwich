import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerReadout

/-! # Width padding preserves a layered computation and pays for its directory -/

namespace RelativizedClasses

/-- Includes the compact query header and the original dimensions' bit lengths. -/
def directoryPaddingBase (family : List Bool → LayerSchedule) (shape : List Bool) : ℕ :=
  (family shape).circuit.addressSpace shape.length + 1

/-- Reserve additional zero wires with a width whose bit length is a fixed power. -/
def directoryPaddedWidth (family : List Bool → LayerSchedule) (power : ℕ) (shape : List Bool) : ℕ :=
  2 ^ directoryPaddingBase family shape ^ (power + 1)

/-- The padded layout contains the entire original wire bank. -/
theorem directoryPaddedWidth_leavesRoom (family : List Bool → LayerSchedule)
    (power : ℕ) (shape : List Bool) : (family shape).width ≤ directoryPaddedWidth family
      power shape := by
  have width : (family shape).width < 2 ^ (family shape).width.size := Nat.size_le.mp le_rfl
  let base := directoryPaddingBase family shape
  have dominates : (family shape).width.size ≤ base := by
    unfold base directoryPaddingBase ParallelBitCircuit.addressSpace
    change (family shape).width.size ≤ 1 + shape.length + (family shape).depth.size +
      (family shape).width.size + 1
    omega
  have positive : 0 < base := by
    unfold base directoryPaddingBase ParallelBitCircuit.addressSpace
    omega
  have powerBound : base ≤ base ^ (power + 1) := by
    rw [pow_succ']
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos positive)
  exact width.le.trans (Nat.pow_le_pow_right (by decide) (dominates.trans powerBound))

/-- Keep the shape, depth and used wire bank while reserving zero-valued extra wires. -/
abbrev directoryPaddedSchedule (family : List Bool → LayerSchedule)
    (power : ℕ) (shape : List Bool) : LayerSchedule :=
  (family shape).zeroExtend (directoryPaddedWidth family power shape)
    (directoryPaddedWidth_leavesRoom family power shape)

/-- Every output bit of the padded schedule equals the original output bit. -/
theorem directoryPaddedSchedule_eval (family : List Bool → LayerSchedule)
    (power : ℕ) (shape : List Bool)
    (literals : Fin (family shape).literalCount → Bool) (index : Fin (family shape).resultCount) :
    (directoryPaddedSchedule family power shape).circuit.eval literals index =
      (family shape).circuit.eval literals index := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.eval_eq_contents,
    LayerSchedule.contents_zeroExtend]

/-- Padding respects an exponential width bound as soon as its compact base is polynomially
bounded. -/
theorem directoryPaddedWidth_le {family : List Bool → LayerSchedule} {power resource exponent : ℕ}
    {shape : List Bool} (base : directoryPaddingBase family shape ≤ resource ^ exponent) :
    (directoryPaddedSchedule family power shape).width ≤ 2 ^ resource ^ (exponent *
      (power + 1)) := by
  change 2 ^ directoryPaddingBase family shape ^ (power + 1) ≤ _
  rw [pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left base _)

end RelativizedClasses
