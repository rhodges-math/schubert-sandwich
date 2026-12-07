import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.RegisterPhasePlacement
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RunRegisterBounds

/-! # Workspace accounting for fixed register programs -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Execute a finite sequence of fixed register operations at their parked boundaries. -/
def registerProgramTM {n : ℕ} : List (TM n) → TM n
  | [] => skipTM
  | op :: more => seqTM op (registerProgramTM more)

/-- Each program phase has its own exact input and output frame and shares one workspace cap. -/
inductive RegisterProgramRun {n : ℕ} (inputLength capacity : ℕ) :
    List (TM n) → MachineTapes n → MachineTapes n → Prop
  | nil {frame : MachineTapes n} (ready : RegisterFrameReady frame inputLength capacity) :
      RegisterProgramRun inputLength capacity [] frame frame
  | next {op : TM n} {more : List (TM n)} {first middle last : MachineTapes n}
      (markers : first.Markers) (parked : middle.Parked)
      (phase : WorkspaceBetween op first middle inputLength capacity)
      (rest : RegisterProgramRun inputLength capacity more middle last) :
      RegisterProgramRun inputLength capacity (op :: more) first last

/-- A verified straight-line register program reuses one workspace window throughout. -/
theorem RegisterProgramRun.workspace {n inputLength capacity : ℕ}
    {ops : List (TM n)} {first last : MachineTapes n}
    (run : RegisterProgramRun inputLength capacity ops first last) (positive : 1 ≤ capacity) :
    WorkspaceBetween (registerProgramTM ops) first last inputLength capacity := by
  induction run with
  | nil ready =>
    exact parkedSkip_between _ ready.parked (MachineTapes.within (tapes := _) _ ready.fits
      ready.inputHead (by
      rw [ready.outputBlank]
      rfl))
  | next markers parked phase rest ih =>
    exact phase.seq_parked positive (markers.cfg _) parked ih

/-- A single canonical register carries its entire word in any enclosing window of that size. -/
theorem RegisterFrameReady.setWord {n inputLength capacity : ℕ} {frame : MachineTapes n}
    (ready : RegisterFrameReady frame inputLength capacity) (slot : Fin n) (word : List Bool)
    (space : word.length + 1 ≤ capacity) :
    RegisterFrameReady (frame.setWork slot (registerWord word)) inputLength capacity :=
  ⟨frame.setWork_parked ready.parked (registerWord_parked word),
    ready.markers.setWork slot _ (registerWord_invariant word),
    ready.fits.setWork slot _ (by change 1 ≤ capacity; omega)
      (fun j farther => registerWord_blank_after j (by omega)), ready.inputHead, ready.outputBlank⟩

end RelativizedClasses
