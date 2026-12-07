import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RegisterDiscipline

/-! # Rewinding several registers under a shared workspace bound -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- A parked register program preserves the read-only input and keeps its final output blank. -/
structure RegisterFrameReady {k : ℕ} (frame : MachineTapes k) (inputLength capacity : ℕ)
    : Prop where
  parked : frame.Parked
  markers : frame.Markers
  fits : frame.RegistersFit capacity
  inputHead : frame.input.head ≤ inputLength + 1
  outputBlank : frame.output = parkedBlank

/-- Rewinding a register changes neither the workspace capacity nor the input and output. -/
theorem RegisterFrameReady.rewindAt {k inputLength capacity : ℕ} {frame : MachineTapes k}
    (ready : RegisterFrameReady frame inputLength capacity) (positive : 1 ≤ capacity)
    (index : Fin k) : RegisterFrameReady (frame.rewindAt index) inputLength capacity :=
  ⟨ready.parked.rewindAt index, ready.markers.rewindAt index,
    ready.fits.rewindAt index positive, ready.inputHead, ready.outputBlank⟩

/-- Applying a list of rewinds to the tape frame gives their exact terminal contents. -/
def rewindRegistersFrame {k : ℕ} : List (Fin k) → MachineTapes k → MachineTapes k
  | [], frame => frame
  | index :: rest, frame => rewindRegistersFrame rest (frame.rewindAt index)

/-- A nonempty sequence of rewinds, with no change to stored words. -/
def rewindRegistersTM {k : ℕ} (head : Fin k) : List (Fin k) → TM k
  | [] => rewindWorkTM head
  | next :: rest => seqTM (rewindWorkTM head) (rewindRegistersTM next rest)

/-- Every rewind fits the same bound, independent of which words it follows. -/
theorem rewindRegisters_between {k inputLength capacity : ℕ} (head : Fin k)
    (rest : List (Fin k)) (frame : MachineTapes k)
    (ready : RegisterFrameReady frame inputLength capacity) (positive : 1 ≤ capacity) :
    let last := rewindRegistersFrame (head :: rest) frame
    WorkspaceBetween (rewindRegistersTM head rest) frame last inputLength (2 * capacity + 2) ∧
      RegisterFrameReady last inputLength capacity := by
  induction rest generalizing head frame with
  | nil =>
    have one := rewindWorkTM_between head frame inputLength capacity ready.parked
      (ready.markers.2.1 head) (frame.within _ ready.fits ready.inputHead (by
        rw [ready.outputBlank]
        rfl))
    exact ⟨one.mono (by omega), ready.rewindAt positive head⟩
  | cons next rest ih =>
    have moved := ready.rewindAt positive head
    have one := rewindWorkTM_between head frame inputLength capacity ready.parked
      (ready.markers.2.1 head) (frame.within _ ready.fits ready.inputHead (by
        rw [ready.outputBlank]
        rfl))
    obtain ⟨tail, repaired⟩ := ih next (frame.rewindAt head) moved
    exact ⟨(one.mono (by omega : capacity + (capacity + 2) ≤ 2 * capacity + 2)).seq_parked
      (by omega) (ready.markers.cfg _) moved.parked tail, repaired⟩

end RelativizedClasses
