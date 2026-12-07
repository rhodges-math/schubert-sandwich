import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelBlocks
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.LayerTail

/-! # Width and time padding for word arithmetic schedules -/

namespace RelativizedClasses

/-- Embed a schedule in a larger register bank, keeping the added registers at zero. -/
abbrev LayerSchedule.zeroExtend (s : LayerSchedule) (width : ℕ) (hwidth : s.width ≤ width)
    : LayerSchedule where
  width := width
  depth := s.depth
  literalCount := s.literalCount
  resultCount := s.resultCount
  literalCount_le := s.literalCount_le.trans hwidth
  resultCount_le := s.resultCount_le.trans hwidth
  gate step wire := if wire < s.width then ((s.gate step wire).restrict s.width).atOffset 0
    else .constant false

/-- Padding the register bank preserves all read values, including the default outside the bank. -/
theorem LayerSchedule.contents_zeroExtend (s : LayerSchedule) (width : ℕ) (hwidth : s.width ≤ width)
    (input : Fin s.literalCount → Bool) (step : ℕ) :
    (s.zeroExtend width hwidth).contents input step = s.contents input step := by
  induction step with
  | zero => rfl
  | succ step ih =>
    funext i
    by_cases hi : i < s.width
    · have hi' := hi.trans_le hwidth
      by_cases hs : step < s.depth
      · simp only [contents, zeroExtend, hs, hi, hi', true_and, ite_true,
        ParallelBitGate.eval_atOffset,
          Nat.zero_add, ih, AddressedGate.eval_restrict]
        congr 1
        funext j
        by_cases hj : j < s.width
        · rw [dite_eq_left hj]
        · rw [dite_eq_right hj, contents_zero_outside s input step j hj]
      · simp [contents, hs]
    · rw [contents_zero_outside s input (step + 1) i hi]
      simp [contents, hi, AddressedGate.eval]

/-- Append layers which copy the result prefix and clear the remaining registers. -/
abbrev LayerSchedule.holdResults (s : LayerSchedule) (extra : ℕ) : LayerSchedule :=
  s.append extra s.resultCount s.resultCount_le (fun _ i =>
    if i < s.resultCount then .copy i else .constant false)

/-- Each added layer returns the original result prefix. -/
theorem LayerSchedule.contents_holdResults (s : LayerSchedule) (extra : ℕ)
    (input : Fin s.literalCount → Bool) (i : Fin s.resultCount) (j : ℕ) (hj : j ≤ extra) :
    (s.holdResults extra).contents input (s.depth + j) i.val = s.contents input s.depth i.val := by
  induction j with
  | zero =>
    rw [Nat.add_zero, contents_append_initial _ _ _ _ _ _ _ le_rfl]
  | succ j ih =>
    have hw : i.val < s.width := i.isLt.trans_le s.resultCount_le
    have hj' := Nat.lt_of_succ_le hj
    rw [Nat.add_succ, contents_append_next s extra s.resultCount s.resultCount_le _ input hj' hw,
      ite_eq_left i.isLt, AddressedGate.eval]
    exact ih hj'.le

end RelativizedClasses
