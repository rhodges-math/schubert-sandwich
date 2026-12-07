import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Padding.FieldPlan

/-! # The old descriptor and the short fields fit the padded address allowance -/

namespace RelativizedClasses

open Complexity

/-- The reserved width exponent dominates all original request lengths. -/
theorem directoryPaddingBase_pos (family : List Bool → LayerSchedule) (shape : List Bool) :
    0 < directoryPaddingBase family shape := by
  unfold directoryPaddingBase ParallelBitCircuit.addressSpace
  omega

/-- The old operands use only the compact shape and the original layer and width bit lengths. -/
theorem directoryCompactPacket_length (family : List Bool → LayerSchedule) (shape : List Bool)
    (layer : Fin (family shape).depth) (low : List Bool)
    (lowFit : low.length ≤ (family shape).width.size) :
    (pair shape (true :: pair layer.val.bits low)).length ≤ 4 * directoryPaddingBase family
      shape := by
  have layerFit : layer.val.bits.length ≤ (family shape).depth.size := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le_size layer.isLt.le
  unfold directoryPaddingBase ParallelBitCircuit.addressSpace
  simp only [pair_length, List.length_cons]
  change 2 * shape.length + 2 + (2 * layer.val.bits.length + 2 + low.length + 1) ≤
    4 * (1 + shape.length + (family shape).depth.size + (family shape).width.size + 1)
  omega

/-- The padding exponent itself is evaluated only on the binary size of the compact shape
summary. -/
theorem paddedDirectoryExponentField_budget (power : ℕ) :
    ∃ factor : ℕ, 0 < factor ∧ ∀ base : ℕ, 0 < base →
      (paddedDirectoryExponentField power).cost base.bits (factor * (base ^ (power + 1) + 1)) := by
  let spec := paddedDirectoryExponentField power
  obtain ⟨coefficient, _, clock⟩ := spec.writer.time_on_short_field 1
  refine ⟨2 * coefficient + 10, by omega, fun base positive => ?_⟩
  let reserved := base ^ (power + 1)
  have base_to_reserved : base ≤ reserved := by
    unfold reserved
    rw [pow_succ']
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos positive)
  have length : base.bits.length ≤ 1 * (base.size + 1) := by rw [Nat.size_eq_bits_len]; omega
  have short := clock base base.bits.length length
  have time : 1 + spec.writer.timeBound.eval base.bits.length ≤ coefficient * (reserved + 1) :=
    short.trans (Nat.mul_le_mul_left _ (by omega))
  have result := spec.writer.computes.output_length_le base.bits
  have reserve : Nat.fromBitsLE (spec.compute base.bits) = reserved := by
    change Nat.fromBitsLE (directoryPaddingPower power base.bits) = _
    rw [directoryPaddingPower, Nat.fromBitsLE_bits, Nat.fromBitsLE_bits]
  change spec.cost base.bits ((2 * coefficient + 10) * (reserved + 1))
  rw [ArithmeticFieldSpec.cost, Nat.add_mul, Nat.mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · have bits := canonicalExponent_length base
    omega
  · exact time.trans (by omega)
  · intro _
    rw [reserve]
    omega

end RelativizedClasses
