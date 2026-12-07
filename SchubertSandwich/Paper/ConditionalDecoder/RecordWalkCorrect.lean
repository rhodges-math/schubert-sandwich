import SchubertSandwich.Paper.ConditionalDecoder.TargetScoreMachineSpec
import SchubertSandwich.Paper.ConditionalDecoder.RecordWalkRound

/-! # Exact numeric meaning of the compact record transition -/

namespace Sandwich

open Complexity LinearProgramming RelativizedClasses

private theorem walkFit_value (width : ℕ) (n : ℕ) (h : n < 2 ^ width) :
    Nat.fromBitsLE (fitTo width n.bits) = n := by
  have hlen : n.bits.length ≤ width := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr h
  rw [fitTo_unsigned_word _ _ hlen, LinearProgramming.binValLE_eq_fromBitsLE, Nat.fromBitsLE_bits,
    word_natCast,
    Nat.fromBitsLE_toBitsLE h]

private theorem walkStart_read (width : ℕ) (found : Bool) (s i : List Bool) :
    recordWalkStart width (recordWalkWord width found s i) = fitTo width s := by
  simp only [recordWalkStart, recordWalkWord, List.drop_succ_cons, List.drop_zero]
  exact List.take_left' (length_fitTo _ _)

private theorem walkIndex_read (width : ℕ) (found : Bool) (s i : List Bool) :
    recordWalkIndex width (recordWalkWord width found s i) = fitTo width i := by
  simp only [recordWalkIndex, recordWalkWord, Nat.add_comm 1 width, List.drop_succ_cons]
  rw [List.drop_left' (length_fitTo _ _)]
  exact List.take_of_length_le (by simp)

private theorem scoreScan_of_startWord (width d : ℕ) {s t : List Bool}
    (he : Nat.fromBitsLE s = Nat.fromBitsLE t) (bins : ℕ → List Bool) :
    targetScoreScanWords width d s bins = targetScoreScanWords width d t bins := by
  have hk : targetScoreKeyWord d s bins = targetScoreKeyWord d t bins := by
    funext i
    simp only [targetScoreKeyWord, he]
  unfold targetScoreScanWords
  rw [hk]

/-- The unencoded state of the schedule scanner. -/
structure RecordWalkState where
  /-- This flag has been set by the unique containing block. -/
  found : Bool
  /-- The position of the current block. -/
  start : ℕ
  /-- The index of the record in the advice. -/
  record : ℕ

/-- The numeric record transition follows the gap and clips the advance at the table end. -/
def targetRecordWalkStep {d : ℕ} (L r : ℕ) (m : Fin d → ℕ) (index : ℕ)
    (state : RecordWalkState) : RecordWalkState :=
  if state.found ∨ L < state.start then state else
    let next := state.start + targetAdvanceLength d L state.start (targetScoreGap m state.start)
    if state.start ≤ r ∧ r < next then ⟨true, state.start, index⟩ else ⟨false, next, index⟩

end Sandwich
