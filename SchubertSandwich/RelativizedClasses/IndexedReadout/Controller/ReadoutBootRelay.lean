import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.ParkedRegisterOps
import Complexitylib.Models.TuringMachine.Subroutines.ParkRewind

/-! # Rewind a callback's two registers and save its short answer -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Rewind the relocated input and result, then copy the result to a fresh register. -/
def readoutRelayTM {n : ℕ} (virtual raw saved : Fin n) : TM n :=
  seqTM (parkRewindWorkTM [virtual, raw]) (copyToVirtualInputTM raw saved)

/-- Keep the callback's input head and park all its work tapes for the result copy. -/
def readoutRelayReady {n : ℕ} (tapes : MachineTapes n) (virtual raw : Fin n) : MachineTapes n :=
  ⟨tapes.input, fun i => if i ∈ [virtual, raw] then ⟨1, (tapes.work i).cells⟩
    else parkTape (tapes.work i), parkedBlank⟩

/-- The saved answer has no garbage beyond its terminating blank. -/
def readoutRelayExit {n : ℕ} (tapes : MachineTapes n) (virtual raw saved : Fin n)
    (answer : List Bool) : MachineTapes n :=
  let ready := readoutRelayReady tapes virtual raw
  (ready.setWork saved (registerWord answer)).setWork raw
    ⟨answer.length + 1, (ready.work raw).cells⟩

/-- Rewinding and copying a short answer use a linear window in the callback workspace and answer.
-/
theorem readoutRelay_between {n : ℕ} (tapes : MachineTapes n) (virtual raw saved : Fin n)
    (virtual_ne_raw : virtual ≠ raw) (saved_ne_virtual : saved ≠ virtual)
    (saved_ne_raw : saved ≠ raw) (inputLength B : ℕ) (hB : 1 ≤ B)
    (inputParked : Parked tapes.input) (inputMarker : tapes.input.StartInvariant)
    (inputFits : tapes.input.head ≤ inputLength + 1)
    (workMarker : ∀ i, (tapes.work i).StartInvariant) (workFits : ∀ i, (tapes.work i).head ≤ B)
    (outputBlank : tapes.output = parkedBlank) (savedBlank : tapes.work saved = parkedBlank)
    (answer : List Bool) (hasAnswer : (tapes.work raw).HasOutput answer) :
    WorkspaceBetween (readoutRelayTM virtual raw saved) tapes
      (readoutRelayExit tapes virtual raw saved answer) inputLength
      (3 * B + 2 * answer.length + 10) ∧
    (readoutRelayExit tapes virtual raw saved answer).Parked := by
  let ready := readoutRelayReady tapes virtual raw
  let rewind := parkRewindWorkTM [virtual, raw]
  let copy := copyToVirtualInputTM raw saved
  have outMarker : tapes.output.StartInvariant :=
    outputBlank ▸ startInvariant_initNil.move .right
  have run := parkRewindWorkTM_hoareTime [virtual, raw] (by simp [virtual_ne_raw]) B hB
    tapes.input tapes.work tapes.output inputMarker workMarker outMarker (fun i _ => workFits i)
  obtain ⟨finish, duration, timeFit, timed, halted, inEq, workEq, outEq⟩ :=
    run tapes.input tapes.work tapes.output ⟨rfl, rfl, rfl⟩
  have finish_eq : finish = ready.atState rewind.qhalt := by
    exact Cfg.ext halted (inEq.trans (parkTape_eq_self inputParked.1)) workEq
      (outEq.trans (by rw [outputBlank]; rfl))
  have startFits : (tapes.atState rewind.qstart).WithinDecisionSpace inputLength B := by
    refine ⟨⟨workFits, ?_⟩, ?_⟩
    · change tapes.input.head ≤ inputLength + B + 1
      omega
    · change tapes.output.head ≤ B + 1
      rw [outputBlank]
      change 1 ≤ B + 1
      omega
  have rewound : WorkspaceBetween rewind tapes ready inputLength
       (3 * B + 2 * answer.length + 10) := by
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at timeFit
    exact (WorkspaceBetween.of_timed startFits (finish_eq ▸ timed)).mono (by omega)
  have readyWork (i : Fin n) : Parked (ready.work i) ∧ (ready.work i).head ≤ B := by
    change Parked (if i ∈ [virtual, raw] then ⟨1, (tapes.work i).cells⟩
        else parkTape (tapes.work i)) ∧
      (if i ∈ [virtual, raw] then (⟨1, (tapes.work i).cells⟩ : Tape)
        else parkTape (tapes.work i)).head ≤ B
    by_cases hi : i ∈ [virtual, raw]
    · rw [ite_eq_left hi]
      exact ⟨⟨le_rfl, (workMarker i).2⟩, hB⟩
    · rw [ite_eq_right hi]
      exact ⟨parkTape_parked (workMarker i), max_le (workFits i) hB⟩
  have readyParked : ready.Parked :=
    ⟨inputParked, fun i => (readyWork i).1, parked_parkedBlank⟩
  have readyFits : (ready.atState copy.qstart).WithinDecisionSpace inputLength B := by
    refine ⟨⟨fun i => (readyWork i).2, ?_⟩, ?_⟩
    · change tapes.input.head ≤ inputLength + B + 1
      omega
    · change 1 ≤ B + 1
      omega
  have rawTape : ready.work raw = ⟨1, (tapes.work raw).cells⟩ := by
    change (if raw ∈ [virtual, raw] then ⟨1, (tapes.work raw).cells⟩
      else parkTape (tapes.work raw)) = _
    rw [ite_eq_left (by simp)]
  have rawOutput : (ready.work raw).HasOutput answer := by
    rw [rawTape]
    exact (Tape.hasOutput_congr (t₁ := ⟨1, (tapes.work raw).cells⟩) (t₂ := tapes.work raw) rfl
      answer).mpr hasAnswer
  have destBlank : ready.work saved = parkedBlank := by
    change (if saved ∈ [virtual, raw] then ⟨1, (tapes.work saved).cells⟩
      else parkTape (tapes.work saved)) = _
    rw [ite_eq_right (by simp [saved_ne_virtual, saved_ne_raw]), savedBlank]
    rfl
  have copied := copyToVirtualInputTM_between saved_ne_raw.symm ready answer inputLength B
    readyParked (congrArg Tape.head rawTape) rawOutput destBlank readyFits
  have marker : CfgStartInvariant (tapes.atState rewind.qstart) :=
    ⟨inputMarker, workMarker, outMarker⟩
  have joined := rewound.seq_parked (by omega) marker readyParked
    (copied.mono (by omega : B + (2 * answer.length + 5) ≤ 3 * B + 2 * answer.length + 10))
  refine ⟨joined, ?_⟩
  apply MachineTapes.setWork_parked
  · exact MachineTapes.setWork_parked readyParked (registerWord_parked _)
  · exact ⟨show 1 ≤ answer.length + 1 by omega, (readyWork raw).1.2⟩

end RelativizedClasses
