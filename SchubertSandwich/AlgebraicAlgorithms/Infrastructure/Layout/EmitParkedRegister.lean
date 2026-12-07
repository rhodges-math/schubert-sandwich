import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.PreparedReadoutDecision
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.BoundedDescriptorCall
import Complexitylib.Models.TuringMachine.Subroutines.CopyOutput

/-! # Emitting a prepared descriptor word -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- A prepared output routine becomes a transcriber on the original input. -/
theorem transcribesAfterSetup {n capacity : ℕ} (setup machine : TM n)
    (input answer : List Bool) {entry finish : MachineTapes n} (positive : 1 ≤ capacity)
    (parked : entry.Parked)
    (prepares : WorkspaceBetween setup (initialMachineTapes n input) entry input.length capacity)
    (runs : WorkspaceBetween machine entry finish input.length capacity)
    (wrote : finish.output.HasOutput answer) :
    TranscribesWithin (seqTM setup machine) input answer capacity := by
  have seam : entry.advanceMarkers = entry := entry.advanceMarkers_eq parked
  have full := prepares.seq positive ((initialMachineTapes_markers n input).cfg _)
    (seam.symm ▸ runs)
  have aligned : (seqTM setup machine).initCfg input =
      (initialMachineTapes n input).atState (seqTM setup machine).qstart := rfl
  rw [TranscribesWithin, aligned]
  obtain ⟨time, trace⟩ := full.2
  exact ⟨full.1, finish.atState _, TM.reaches_of_reachesIn trace, rfl, wrote⟩

end RelativizedClasses
