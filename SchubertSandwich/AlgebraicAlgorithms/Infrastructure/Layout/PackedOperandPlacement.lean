import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.PackedOperandProgram
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.ParkedRegisterAppend
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.TransformRegister
import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutBootCallback

/-! # Composing packed operand jobs without disturbing the retained register words -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Place a clocked word transform on a dedicated block, with the original packet retained. -/
theorem registerTransform_placed {n inputLength capacity : ℕ} {f : List Bool → List Bool}
    (op : RegisterTransform f) (slots : Fin (op.workCount + 2) ↪ Fin n) (destination : Fin n)
    (outside : destination ∉ Set.range slots) (frame : MachineTapes n)
    (ready : RegisterFrameReady frame inputLength capacity) (word : List Bool)
    (packet : frame.work (slots (callbackInputTape op.workCount)) = registerWord word)
    (spare : ∀ i, i ≠ callbackInputTape op.workCount → frame.work (slots i) = parkedBlank)
    (blank : frame.work destination = parkedBlank)
    (length : word.length ≤ capacity) (cost : 1 + op.timeBound.eval word.length ≤ capacity)
    (capacityOut : (f word).length + 1 ≤ capacity) :
    ∃ last, WorkspaceBetween (transformRegisterTM op slots destination) frame last
        inputLength (3 * capacity + 5) ∧
      RegisterFrameReady last inputLength capacity ∧ last.input = frame.input ∧
      last.work destination = registerWord (f word) ∧
      last.work (slots (callbackInputTape op.workCount)) = registerWord word ∧
      (∀ i, i ∉ Set.range slots → i ≠ destination → last.work i = frame.work i) := by
  have entry (i : Fin (op.workCount + 2)) :
      frame.work (slots i) = op.machine.applyPre word frame.input i := by
    change frame.work (slots i) = (shortCallbackEntry op.machine frame.input word).work i
    rw [shortCallbackEntry_at]
    by_cases source : i = callbackInputTape op.workCount
    · subst i
      simpa using packet
    · simpa [source] using spare i source
  obtain ⟨last, machine, parked, marker, fit, input, output, stayed, result, unchanged⟩ :=
    transformRegister_run op slots destination outside frame inputLength capacity word
      ready.parked ready.markers ready.fits ready.inputHead ready.outputBlank blank
      entry length cost capacityOut
  exact ⟨last, machine, ⟨parked, marker, fit, input.symm ▸ ready.inputHead, output⟩,
    input, result, stayed, unchanged⟩

end RelativizedClasses
