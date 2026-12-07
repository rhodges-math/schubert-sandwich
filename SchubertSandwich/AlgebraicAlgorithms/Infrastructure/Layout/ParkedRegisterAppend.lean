import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.RegisterWordAppend
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.RewindRegisters
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RunRegisterBounds

/-! # Appending and parking a register word -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Append the current suffix, then park the two affected words at cell one. -/
def appendAndParkTM {n : ℕ} (source dest : Fin n) : TM n :=
  seqTM (copyWorkToWorkTM source dest) (rewindRegistersTM source [dest])

/-- Extending the window leaves a prepared register frame valid. -/
theorem RegisterFrameReady.mono {n inputLength small large : ℕ} {frame : MachineTapes n}
    (ready : RegisterFrameReady frame inputLength small) (enough : small ≤ large) :
    RegisterFrameReady frame inputLength large :=
  ⟨ready.parked, ready.markers,
    fun i => ⟨(ready.fits i).1.trans enough, fun j outside =>
      (ready.fits i).2 j (lt_of_le_of_lt enough outside)⟩, ready.inputHead, ready.outputBlank⟩

/-- The terminal frame retains all source cells and installs the concatenated canonical word. -/
theorem appendAndPark_between {n inputLength capacity : ℕ} {source dest : Fin n}
    (different : source ≠ dest) (start : MachineTapes n)
    (ready : RegisterFrameReady start inputLength capacity)
    {before suffix : List Bool}
    (available : (start.work source).HasBinarySuffix suffix)
    (written : (start.work dest).HasBinaryPrefix before) :
    let bound := capacity + suffix.length + 1
    let finish := (start.rewindAt source).setWork dest (registerWord (before ++ suffix))
    WorkspaceBetween (appendAndParkTM source dest) start finish inputLength (2 * bound + 2) ∧
      RegisterFrameReady finish inputLength bound := by
  let bound := capacity + suffix.length + 1
  let finish := (start.rewindAt source).setWork dest (registerWord (before ++ suffix))
  have initial := start.within (copyWorkToWorkTM source dest).qstart
    ready.fits ready.inputHead (by rw [ready.outputBlank]; rfl)
  obtain ⟨middle, appended, parked, inputSame, outputSame, elsewhere, sourceCells, result⟩ :=
    appendRegister_between different ready.parked available written initial
  have marker := appended.markers ready.markers
  have earlier : RegisterFrameReady middle inputLength bound :=
    ⟨parked, marker, appended.registersFit (ready.mono (by omega)).fits,
      inputSame.symm ▸ ready.inputHead, outputSame.trans ready.outputBlank⟩
  obtain ⟨rewinds, terminal⟩ := rewindRegisters_between source [dest] middle earlier
    (by unfold bound; omega)
  have answer : (middle.rewindAt source).rewindAt dest = finish := by
    refine MachineTapes.ext_work inputSame (fun i => ?_) outputSame
    by_cases isDest : i = dest
    · subst i
      change ((middle.rewindAt source).setWork dest _).work dest =
        ((start.rewindAt source).setWork dest _).work dest
      rw [MachineTapes.setWork_at, MachineTapes.setWork_at]
      have untouched : (middle.rewindAt source).work dest = middle.work dest :=
        MachineTapes.setWork_elsewhere _ different.symm _
      rw [untouched]
      exact Tape.ext rfl (result.cells_eq_init (marker.2.1 dest).1)
    · rw [show ((middle.rewindAt source).rewindAt dest).work i =
          (middle.rewindAt source).work i from MachineTapes.setWork_elsewhere _ isDest _,
        show finish.work i = (start.rewindAt source).work i from
          MachineTapes.setWork_elsewhere _ isDest _]
      by_cases isSource : i = source
      · subst i
        change (middle.setWork source _).work source = (start.setWork source _).work source
        rw [MachineTapes.setWork_at, MachineTapes.setWork_at]
        exact Tape.ext rfl sourceCells
      · rw [show (middle.rewindAt source).work i = middle.work i from
            MachineTapes.setWork_elsewhere _ isSource _,
          show (start.rewindAt source).work i = start.work i from
            MachineTapes.setWork_elsewhere _ isSource _]
        exact elsewhere i isSource isDest
  change WorkspaceBetween _ middle ((middle.rewindAt source).rewindAt dest) inputLength
    (2 * bound + 2) at rewinds
  change RegisterFrameReady ((middle.rewindAt source).rewindAt dest) inputLength bound at terminal
  rw [answer] at rewinds terminal
  exact ⟨(appended.mono (by unfold bound; omega :
    capacity + suffix.length + 1 ≤ 2 * bound + 2)).seq_parked
    (by omega) (ready.markers.cfg _) parked rewinds, terminal⟩

end RelativizedClasses
