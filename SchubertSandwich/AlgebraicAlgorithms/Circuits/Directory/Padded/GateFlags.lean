import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Padded.GateRange
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.LinearAddressNormalization

/-! # Checked flag extraction for a padded instruction -/

namespace RelativizedClasses

open Complexity Complexity.TM

namespace PaddedGateMachines

variable {family : List Bool → LayerSchedule}

/-- The three advertised write registers are the only ones changed by the cutoff scans. -/
theorem afterCompare_work_elsewhere (m : PaddedGateMachines family) (shape : List Bool) (wire : ℕ)
    (first : MachineTapes m.count) (i : Fin m.count)
    (no6 : i ≠ m.live 6) (no7 : i ≠ m.live 7) (no8 : i ≠ m.live 8) :
    (m.afterCompare first shape wire).work i = first.work i :=
  (MachineTapes.setWork_elsewhere _ no8 _).trans
    ((MachineTapes.setWork_elsewhere _ no7 _).trans (MachineTapes.setWork_elsewhere _ no6 _))

/-- Read the last bit of both histories without allocating a second widened copy. -/
theorem flags_between (m : PaddedGateMachines family) (shape : List Bool) (layer wire : ℕ)
    {inputLength cap : ℕ} (first : MachineTapes m.count)
    (ready : RegisterFrameReady first inputLength cap) (start : m.Start first shape layer wire)
    (wireRoom : wire.bits.length + 2 ≤ cap) (cutRoom : (family shape).width.size + 2 ≤ cap)
    (highTime : 1 + m.flag.timeBound.eval (highWord (family := family) shape wire).length ≤ cap)
    (lowTime : 1 + m.flag.timeBound.eval (family shape).width.size ≤ cap) :
    ∃ finish,
      WorkspaceBetween
        (seqTM (seqTM (embedWorkTM binaryCutTM m.cutSlots)
          (embedWorkTM (parkedBinaryScanTM compareAddressDigit false) m.compareSlots))
          (embedWorkTM (lastFlagPairTM m.flag) m.flagSlots))
        first finish inputLength (4 * cap + 5) ∧
      RegisterFrameReady finish inputLength cap ∧
      finish.work m.highTag = registerWord [highFlag (family := family) shape wire] ∧
      finish.work m.lowTag = registerWord [lowFlag (family := family) shape wire] ∧
      (∀ i, i ∉ Set.range m.flagSlots → finish.work i = (m.afterCompare first shape wire).work
        i) := by
  let low := lowWord (family := family) shape wire
  let high := highWord (family := family) shape wire
  let history := compareWord (family := family) shape wire
  let checked := m.afterCompare first shape wire
  obtain ⟨compare, checkedReady⟩ := m.compare_between shape layer wire first ready start
    wireRoom cutRoom
  let localFrame := checked.atSlots m.flagSlots
  have source (i : Fin 2) :
      m.flagSlots (lastFlagPairLive m.flag (Fin.castLE (by decide : 2 ≤ 4) i)) =
        m.live (historyCoordinates i) := by
    have fits : (lastFlagPairLive m.flag (Fin.castLE (by decide : 2 ≤ 4) i)).val < 2 := by
      simpa only [tapeSlice_val, Nat.zero_add, Fin.val_castLE] using i.isLt
    rw [borrowTapes_input _ _ _ _ fits]
    apply congrArg (fun j => m.live (historyCoordinates j))
    exact Fin.ext (Nat.zero_add _)
  have highStored : localFrame.work (lastFlagPairLive m.flag 0) = registerWord high := by
    change checked.work (m.flagSlots (lastFlagPairLive m.flag 0)) = _
    rw [show m.flagSlots (lastFlagPairLive m.flag 0) = m.live 7 from source 0]
    exact (MachineTapes.setWork_elsewhere _ (m.live_ne (by decide : (7 : Fin 12) ≠ 8)) _).trans
      (MachineTapes.setWork_at _ _ _)
  have historyStored : localFrame.work (lastFlagPairLive m.flag 1) = registerWord history := by
    change checked.work (m.flagSlots (lastFlagPairLive m.flag 1)) = _
    rw [show m.flagSlots (lastFlagPairLive m.flag 1) = m.live 8 from source 1]
    exact MachineTapes.setWork_at _ _ _
  have free (i : Fin (lastFlagPairCount m.flag)) (away : 2 ≤ i.val) :
      localFrame.work i = parkedBlank := by
    have pos : (m.flagSlots i).val = 12 + (i.val - 2) :=
      borrowTapes_scratch _ _ _ _ away
    have reserved (j : Fin 12) : m.flagSlots i ≠ m.live j := by
      intro eq
      have v := congrArg Fin.val eq
      rw [pos] at v
      change 12 + (i.val - 2) = 0 + j.val at v
      have small := j.isLt
      omega
    exact (afterCompare_work_elsewhere m shape wire first _ (reserved 6) (reserved 7)
      (reserved 8)).trans
      (start.blank _ (by rw [pos]; omega))
  have historyLength : history.length = (family shape).width.size := by
    rw [show history = binaryZipScan compareAddressDigit false low (family shape).width.bits
      from rfl,
      binaryZipScan_length, Nat.size_eq_bits_len]
  have tailLength : high.length ≤ wire.bits.length := by
    simp only [high, highWord, List.length_drop]
    omega
  obtain ⟨localEnd, extraction, localReady, _, highBit, lowBit⟩ :=
    lastFlagPair_between m.flag localFrame (checkedReady.atSlots _) high history highStored
      historyStored free
      (by omega) (by omega) highTime (by rw [historyLength]; exact lowTime)
  let finish := localEnd.embed m.flagSlots checked.work
  have finishReady := localReady.embed checkedReady m.flagSlots
  have highCorrect : high.getLastD false = highFlag (family := family) shape wire :=
    addressBits_drop_last wire (family shape).width.size
  have length : low.length = (family shape).width.bits.length := by
    rw [show low = addressAtWidth (family shape).width.size wire.bits from rfl, addressAtWidth_eq,
      Nat.length_toBitsLE, Nat.size_eq_bits_len]
  have lowCorrect : history.getLastD false = lowFlag (family := family) shape wire := by
    change (binaryZipScan compareAddressDigit false low (family shape).width.bits).getLastD
      false = _
    rw [binaryZipScan_compare _ _ _ length]
    simp only [low, lowWord, addressAtWidth_eq, Nat.fromBitsLE_bits, Nat.fromBitsLE_toBitsLE_mod,
      lowFlag, Bool.false_eq_true, and_false, or_false]
  have highHere : finish.work m.highTag = registerWord [highFlag (family := family) shape wire] :=
    (MachineTapes.embed_at _ _ _ _).trans (highBit.trans (congrArg (fun b => registerWord
      [b]) highCorrect))
  have lowHere : finish.work m.lowTag = registerWord [lowFlag (family := family) shape wire] :=
    (MachineTapes.embed_at _ _ _ _).trans (lowBit.trans (congrArg (fun b => registerWord
      [b]) lowCorrect))
  have run := WorkspaceBetween.seq_parked (by omega) (ready.markers.cfg _) checkedReady.parked
    (compare.mono (by omega)) (extraction.onSlots checkedReady (by omega))
  exact ⟨finish, run, finishReady, highHere, lowHere, fun i apart => MachineTapes.embed_outside
    _ _ _ apart⟩

end PaddedGateMachines

end RelativizedClasses
