import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutBootLayout
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.PairParkedRegisters
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.TransformRegister

/-! # Prepare the first indexed evaluation frame from the two parked boot words -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Pair two setup words and compute a short value in a separate block. -/
noncomputable def pairAndTransformRegistersTM {n : ℕ} {f : List Bool → List Bool}
    (op : RegisterTransform f) (pairs : Fin 3 ↪ Fin n)
    (slots : Fin (op.workCount + 2) ↪ Fin n) (target : Fin n) : TM n :=
  seqTM (pairParkedRegistersTM pairs) (transformRegisterTM op slots target)

/-- Pairing and transforming short words retain both the input tape and the paired packet. -/
theorem pairAndTransformRegisters_between {n : ℕ} {f : List Bool → List Bool}
    (op : RegisterTransform f) (pairs : Fin 3 ↪ Fin n)
    (slots : Fin (op.workCount + 2) ↪ Fin n) (target : Fin n)
    (virtual : readoutCallRequest slots = pairs 2)
    (blockSeparate : ∀ i, i ≠ callbackInputTape op.workCount →
      slots i ∉ Set.range pairs)
    (targetSeparate : target ∉ Set.range pairs) (targetOutside : target ∉ Set.range slots)
    (first : MachineTapes n) (header dimensions : List Bool) (inputLength capacity : ℕ)
    (parked : first.Parked) (markers : first.Markers) (fit : first.RegistersFit capacity)
    (inputFits : first.input.head ≤ inputLength + 1) (outputBlank : first.output = parkedBlank)
    (headerStored : first.work (pairs 0) = registerWord header)
    (dimsStored : first.work (pairs 1) = registerWord dimensions)
    (pairBlank : first.work (pairs 2) = parkedBlank) (saveBlank : first.work target = parkedBlank)
    (workBlank : ∀ i, i ≠ callbackInputTape op.workCount →
      first.work (slots i) = parkedBlank)
    (pairTime : pairInputWorkTime header dimensions + 1 ≤ capacity)
    (packetFit : (pair header dimensions).length ≤ capacity)
    (frameTime : 1 + op.timeBound.eval (pair header dimensions).length ≤ capacity)
    (frameFit : (f (pair header dimensions)).length + 1 ≤ capacity) :
    ∃ last, WorkspaceBetween (pairAndTransformRegistersTM op pairs slots target)
      first last inputLength
        (3 * capacity + 5) ∧ last.Parked ∧ last.Markers ∧ last.RegistersFit capacity ∧
      last.input = first.input ∧ last.output = parkedBlank ∧
      last.work target = registerWord (f (pair header dimensions)) ∧
      last.work (pairs 2) = registerWord (pair header dimensions) ∧
      ∀ i, i ∉ Set.range pairs → i ∉ Set.range slots → i ≠ target → last.work i = first.work i := by
  obtain ⟨packed, pairRun, pairParked, pairMarkers, pairFit, pairInput, pairOutput, pairWord,
      outside⟩ := pairParkedRegisters_run pairs first header dimensions inputLength capacity
    parked markers fit inputFits outputBlank headerStored dimsStored pairBlank pairTime
  let packet := pair header dimensions
  have ready (i : Fin (op.workCount + 2)) :
      packed.work (slots i) = op.machine.applyPre packet packed.input i := by
    change packed.work (slots i) = (shortCallbackEntry op.machine packed.input packet).work i
    rw [shortCallbackEntry_at]
    by_cases h : i = callbackInputTape op.workCount
    · subst i
      rw [ite_eq_left rfl]
      change packed.work (readoutCallRequest slots) = _
      rw [virtual]
      exact pairWord
    · rw [ite_eq_right h, outside _ (blockSeparate i h)]
      exact workBlank i h
  have saveReady : packed.work target = parkedBlank :=
    (outside target targetSeparate).trans saveBlank
  obtain ⟨last, frameRun, finalParked, finalMarkers, finalFit, finalInput, finalOutput, source,
      saved, finalOutside⟩ := transformRegister_run op slots target targetOutside packed
    inputLength capacity packet pairParked pairMarkers pairFit (by rwa [pairInput]) pairOutput
    saveReady ready packetFit frameTime frameFit
  have joined := (pairRun.mono (by omega : 2 * capacity + 2 ≤ 3 * capacity + 5)).seq_parked
    (by omega) (markers.cfg _) pairParked frameRun
  have kept : last.work (readoutCallRequest slots) = registerWord packet := source
  rw [virtual] at kept
  exact ⟨last, joined, finalParked, finalMarkers, finalFit, finalInput.trans pairInput,
    finalOutput, saved, kept, fun i a b c => (finalOutside i b c).trans (outside i a)⟩

end RelativizedClasses
