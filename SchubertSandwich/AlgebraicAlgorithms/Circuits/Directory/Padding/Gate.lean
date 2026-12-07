import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.WidthPadding

/-! # Exact gate codes in the original and padded wire ranges -/

namespace RelativizedClasses

private theorem offsetZero_code {small large : ℕ} (room : small ≤ large) (gate : ParallelBitGate
    small) :
    ((gate.atOffset 0).restrict large).code = gate.code := by
  cases gate with
  | constant b => rfl
  | copy i =>
    simp [ParallelBitGate.atOffset, AddressedGate.restrict, ParallelBitGate.code,
      i.isLt.trans_le room]
  | neg i =>
    simp [ParallelBitGate.atOffset, AddressedGate.restrict, ParallelBitGate.code,
      i.isLt.trans_le room]
  | conj i j =>
    simp [ParallelBitGate.atOffset, AddressedGate.restrict, ParallelBitGate.code,
      i.isLt.trans_le room, j.isLt.trans_le room]
  | disj i j =>
    simp [ParallelBitGate.atOffset, AddressedGate.restrict, ParallelBitGate.code,
      i.isLt.trans_le room, j.isLt.trans_le room]

/-- A padded instruction has the original code when its wire is in range. -/
theorem directoryPaddedGate_inRange (family : List Bool → LayerSchedule)
    (power : ℕ) (shape : List Bool)
    (layer : Fin (directoryPaddedSchedule family power shape).depth)
    (wire : Fin (directoryPaddedSchedule family power shape).width)
    (inside : wire.val < (family shape).width) :
    ((directoryPaddedSchedule family power shape).circuit.gate layer wire).code =
      ((family shape).circuit.gate layer ⟨wire.val, inside⟩).code := by
  change (((if wire.val < (family shape).width then
    (((family shape).gate layer.val wire.val).restrict (family shape).width).atOffset 0
    else .constant false).restrict (directoryPaddedWidth family power shape))).code = _
  rw [ite_eq_left inside]
  exact offsetZero_code (directoryPaddedWidth_leavesRoom family power shape) _

/-- A gate on a reserved wire is the constant false instruction. -/
theorem directoryPaddedGate_outside (family : List Bool → LayerSchedule)
    (power : ℕ) (shape : List Bool)
    (layer : Fin (directoryPaddedSchedule family power shape).depth)
    (wire : Fin (directoryPaddedSchedule family power shape).width)
    (outside : ¬ wire.val < (family shape).width) :
    ((directoryPaddedSchedule family power shape).circuit.gate layer wire).code =
      [false, false, false] := by
  change (((if wire.val < (family shape).width then
    (((family shape).gate layer.val wire.val).restrict (family shape).width).atOffset 0
    else .constant false).restrict (directoryPaddedWidth family power shape))).code = _
  simp only [ite_eq_right outside, AddressedGate.restrict, ParallelBitGate.code]

end RelativizedClasses
