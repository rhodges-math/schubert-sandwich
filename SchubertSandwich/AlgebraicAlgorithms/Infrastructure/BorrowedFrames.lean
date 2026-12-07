import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.BorrowedTapes
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.RegisterPhasePlacement

/-! # Executing one register frame on designated tapes -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Restrict a frame to the designated work tapes and retain the original input and final output. -/
def MachineTapes.atSlots {k n : ℕ} (frame : MachineTapes n) (slots : Fin k ↪ Fin n) :
    MachineTapes k :=
  ⟨frame.input, frame.work ∘ slots, frame.output⟩

/-- Taking a selected local register frame retains its workspace contract. -/
theorem RegisterFrameReady.atSlots {k n inputLength cap : ℕ} {frame : MachineTapes n}
    (ready : RegisterFrameReady frame inputLength cap) (slots : Fin k ↪ Fin n) :
    RegisterFrameReady (frame.atSlots slots) inputLength cap :=
  ⟨⟨ready.parked.1, fun i => ready.parked.2.1 (slots i), ready.parked.2.2⟩,
    ⟨ready.markers.1, fun i => ready.markers.2.1 (slots i), ready.markers.2.2⟩,
    fun i => ready.fits (slots i), ready.inputHead, ready.outputBlank⟩

/-- Execute the selected local machine while preserving every unused register. -/
theorem WorkspaceBetween.onSlots {k n inputLength budget cap : ℕ} {machine : TM k}
    {frame : MachineTapes n} {finish : MachineTapes k} {slots : Fin k ↪ Fin n}
    (run : WorkspaceBetween machine (frame.atSlots slots) finish inputLength budget)
    (ready : RegisterFrameReady frame inputLength cap) (enough : cap ≤ budget) :
    WorkspaceBetween (embedWorkTM machine slots) frame (finish.embed slots frame.work)
      inputLength budget :=
  run.placed ready enough slots rfl rfl (fun _ => rfl)

/-- Combining a parked local finish with a parked enclosing frame leaves every tape parked. -/
theorem MachineTapes.parked_embed {k n : ℕ} {localLast : MachineTapes k}
    {frame : MachineTapes n} (locally : localLast.Parked) (globally : frame.Parked)
    (slots : Fin k ↪ Fin n) : (localLast.embed slots frame.work).Parked := by
  refine ⟨locally.1, fun i => ?_, locally.2.2⟩
  by_cases selected : i ∈ Set.range slots
  · obtain ⟨j, rfl⟩ := selected
    rw [MachineTapes.embed_at]
    exact locally.2.1 j
  · rw [MachineTapes.embed_outside _ _ _ selected]
    exact globally.2.1 i

end RelativizedClasses
