import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordWordExecution

/-! # Give each record a fixed number of internal readout phases -/

namespace RelativizedClasses

/-- Number a phase inside its record's consecutive block. -/
def recordPhaseRank (phases record phase : ℕ) : ℕ := record * phases + phase

/-- A call may use an earlier phase of its record or any phase of a strictly earlier record. -/
theorem recordPhaseRank_call {phases child parent cphase pphase : ℕ} (hc : cphase < phases)
    (h : child < parent ∨ (child = parent ∧ cphase < pphase)) :
    recordPhaseRank phases child cphase < recordPhaseRank phases parent pphase := by
  rcases h with h | ⟨rfl, h⟩
  · calc
      _ < (child + 1) * phases := by
        unfold recordPhaseRank
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left hc _
      _ ≤ parent * phases := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)
      _ ≤ _ := Nat.le_add_right _ _
  · exact Nat.add_lt_add_left h _

/-- Charging all internal phases to their record gives the same per-record space estimate. -/
theorem RecordStack.phaseCode_length_le {Frame : Type} (controller : RecordController Frame)
    (code : Frame → List Bool) (stack : RecordStack Frame) (records phases width : ℕ)
    (rank : stack.Ranked controller (records * phases))
    (hcode : ∀ f ∈ stack.frames, (code f).length ≤ width) :
    (stack.code code).length ≤ (records + 1) * (phases * (2 * width + 2) + 2) := by
  calc
    _ ≤ (2 * width + 2) * (records * phases) + 2 :=
      RecordStack.code_length_le controller code rank hcode
    _ = records * (phases * (2 * width + 2)) + 2 := by ring
    _ ≤ (records + 1) * (phases * (2 * width + 2) + 2) := by
      rw [Nat.add_mul, Nat.one_mul]
      refine Nat.add_le_add ?_ (Nat.le_add_left _ _)
      exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

end RelativizedClasses
