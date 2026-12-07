import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.LayerSchedule

/-! # Appending instruction layers to a fixed register array -/

namespace RelativizedClasses

/-- Append a schedule of layers, with unchanged width and an updated result prefix. -/
abbrev LayerSchedule.append (s : LayerSchedule) (steps results : ℕ) (hresults : results ≤ s.width)
    (tail : ℕ → ℕ → AddressedGate) : LayerSchedule where
  width := s.width
  depth := s.depth + steps
  literalCount := s.literalCount
  resultCount := results
  literalCount_le := s.literalCount_le
  resultCount_le := hresults
  gate step wire := if step < s.depth then s.gate step wire else tail (step - s.depth) wire

/-- Appending layers preserves the contents of every wire through the original final layer. -/
theorem LayerSchedule.contents_append_initial (s : LayerSchedule) (steps results : ℕ)
    (hresults : results ≤ s.width) (tail : ℕ → ℕ → AddressedGate)
    (input : Fin s.literalCount → Bool) (layer : ℕ) (hl : layer ≤ s.depth) :
    (s.append steps results hresults tail).contents input layer = s.contents input layer := by
  induction layer with
  | zero => rfl
  | succ layer ih =>
    have hs : layer < s.depth := Nat.lt_of_succ_le hl
    have ht : layer < s.depth + steps := by omega
    funext i
    simp only [contents, append, hs, ht, true_and, ite_true]
    rw [ih (Nat.le_of_lt hs)]

/-- A valid wire in a new layer reads from the preceding whole register array. -/
theorem LayerSchedule.contents_append_next (s : LayerSchedule) (steps results : ℕ)
    (hresults : results ≤ s.width) (tail : ℕ → ℕ → AddressedGate)
    (input : Fin s.literalCount → Bool) {step wire : ℕ} (hs : step < steps) (hw : wire < s.width) :
    (s.append steps results hresults tail).contents input (s.depth + step + 1) wire =
      (tail step wire).eval ((s.append steps results hresults tail).contents input (s.depth
        + step)) := by
  have hsince : ¬ s.depth + step < s.depth := by omega
  simp only [contents, append, Nat.add_lt_add_iff_left, hs, hw, and_self, ite_true,
    hsince, ite_false, Nat.add_sub_cancel_left]

end RelativizedClasses
