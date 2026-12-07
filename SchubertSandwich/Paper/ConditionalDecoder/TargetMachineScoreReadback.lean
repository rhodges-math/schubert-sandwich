import SchubertSandwich.Paper.ConditionalDecoder.TargetMachinePivot
import SchubertSandwich.Paper.ConditionalDecoder.TargetScoreMachineSpec

/-! # The packed score reader chooses the exact pivot and score gap of the current slab -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- The score packet contains the first minimum by coordinate order and the numerical gap. -/
theorem targetMachineScoreRead_spec {n L : ℕ}
    (hd : 2 ≤ 2 * (n * n)) (triple : Fin 3 → Equiv.Perm (Fin n)) (c : TargetChart n)
    (m : Fin (2 * (n * n)) → Fin (targetRadiusExponent (2 * (n * n)) L + 1))
    (records : List TargetAdvanceRecord) (address : List Bool) (s : ℕ) (hs : s ≤ L) :
    ∃ p ∈ (targetScoreOrder (fun i => (m i).val) s).head?,
      targetMachineScoreRead (targetDecoderMachineWord n L (targetDecoderAdvice triple c m records)
        address) s.bits =
        pair p.val.bits (targetScoreGap (fun i => (m i).val) s).bits := by
  let d := 2 * (n * n)
  let x := targetDecoderMachineWord n L (targetDecoderAdvice triple c m records) address
  let bin (i : Fin d) := (m i).val
  obtain ⟨hn, hL, hadv, _⟩ := targetMachineInput_fields n L (targetDecoderAdvice triple c m
    records) address
  change targetMachineAdviceWord x = targetDecoderAdvice triple c m records at hadv
  change targetMachineRank x = n at hn
  change targetMachineLengthWord x = L.bits at hL
  have fd : targetMachineDimension x = d := by rw [targetMachineDimension, hn]
  have bins : targetMachineBinWord x = targetBinCode m := by
    simp only [targetMachineBinWord, hadv, targetDecoderAdvice, pairFst_pair, pairSnd_pair]
  have rlist : targetMachineRecords x = bitstringListCode (records.map
    TargetAdvanceRecord.code) := by
    simp only [targetMachineRecords, hadv, targetDecoderAdvice, pairSnd_pair]
  have rcount : (pairFst (targetMachineRecords x)).length = records.length := by
    rw [rlist]
    simp [bitstringListCode]
  have reads (i : Fin d) : Nat.fromBitsLE (targetMachineBinAt x i.val) = bin i := by
    rw [targetMachineBinAt, fd, hL, Nat.fromBitsLE_bits, bins]
    simpa only [fixedFieldValue, LinearProgramming.binValLE_eq_fromBitsLE, bin] using
      targetBinCode_read m i
  have hwidth := (targetRecordWalkWidth_spec (records := records.length) (j := 0)
    (hs.trans (Nat.le_add_right _ _)) (Nat.zero_le _) bin
    (fun i => Nat.le_of_lt_succ (m i).isLt)).2.2
  obtain ⟨p, hp, key, gap⟩ := targetScoreScans_spec hd bin s
  have h := targetScoreScanWords_eq hd (targetRecordWalkWidth d L records.length) s bin
    (targetMachineBinAt x) reads hwidth
  refine ⟨p, hp, ?_⟩
  change targetMachineScoreRead x s.bits = _
  unfold targetMachineScoreRead
  dsimp only
  rw [fd, hL, Nat.fromBitsLE_bits, rcount, h.1, h.2, key, gap]

end Sandwich
