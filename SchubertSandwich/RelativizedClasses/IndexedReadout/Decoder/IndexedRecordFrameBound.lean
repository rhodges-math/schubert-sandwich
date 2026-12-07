import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.IndexedPhaseStart

/-! # Save only the packed state of an indexed machine -/

namespace RelativizedClasses

open Complexity CircuitIteration

private theorem inputHead_bound_size (header length space : ℕ) :
    (header + length + space + 1).size ≤ header + length.size + space + 2 := by
  have hp : 0 < (2 : ℕ) ^ length.size := Nat.two_pow_pos _
  have hl := Nat.lt_size_self length
  have hpow : header + space + 2 < (2 : ℕ) ^ (header + space + 2) := Nat.lt_two_pow_self
  apply Nat.size_le.mpr
  rw [show header + length.size + space + 2 = length.size + (header + space + 2) by omega, pow_add]
  calc
    header + length + space + 1 < 2 ^ length.size + (header + space + 1) := by omega
    _ ≤ 2 ^ length.size * (header + space + 2) := by
      rw [show header + space + 2 = 1 + (header + space + 1) by omega, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hp) _
    _ ≤ _ := Nat.mul_le_mul_left _ hpow.le

/-- A stored indexed machine frame charges the binary literal address, the computed writable tapes,
and the short metadata for restoring the caller. -/
theorem indexedRecordFrame_length_le {k space length : ℕ} {M : TM k}
    (low high : Bool) (record : ℕ) (header metadata : List Bool)
    (literal : Fin length → Bool) (worker : VirtualWorkerState M)
    (decided : ∃ answer, DecidesBitWithin M (header ++ List.ofFn literal) answer space)
    (reach : VirtualWorkerState.reaches (indexedLiteralCells header literal)
      (VirtualWorkerState.init M) worker) :
    (phasedRecordFrame low high record (worker.packet header metadata length space)).length ≤
      2 * record.size + 6 * (header.length + length.size + space) + 2 * metadata.length + 24 +
        windowStateWidth k (Fintype.card M.Q) (space + 3) := by
  have hp := worker.packet_length_le header metadata literal decided reach
  have hh := inputHead_bound_size header.length length space
  have hrecord := (Nat.size_eq_bits_len record).symm
  have hlength := (Nat.size_eq_bits_len length).symm
  simp only [phasedRecordFrame, List.length_cons, pair_length]
  omega

end RelativizedClasses
