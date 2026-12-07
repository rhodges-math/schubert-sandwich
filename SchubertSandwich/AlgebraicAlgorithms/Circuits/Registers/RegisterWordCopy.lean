import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.ParkedRegisterAppend
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Binary.CursorFrames

/-! # Copying one whole canonical register without consuming it -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Copy the word into a blank destination, restoring the source head to cell one. -/
theorem copyRegisterWord_between {n inputLength capacity : ℕ}
    (first : MachineTapes n) (ready : RegisterFrameReady first inputLength capacity)
    {source target : Fin n} (different : source ≠ target) (word : List Bool)
    (stored : first.work source = registerWord word)
    (blank : first.work target = parkedBlank) (fits : word.length + 1 ≤ capacity) :
    let finish := first.setWork target (registerWord word)
    WorkspaceBetween (appendAndParkTM source target) first finish inputLength (4 * capacity + 2) ∧
      RegisterFrameReady finish inputLength capacity := by
  have origin : (first.work source).HasBinarySuffix word := by
    rw [stored]
    exact binaryWordCursor_suffix word 0
  have available : (first.work target).HasBinaryPrefix [] := by
    rw [blank]
    exact binaryWordCursor_prefix []
  have run := appendAndPark_between different first ready origin available
  have same : first.rewindAt source = first := by
    refine MachineTapes.ext_work ?_ ?_ ?_
    · rfl
    · intro i
      by_cases chosen : i = source
      · subst i
        rw [show (first.rewindAt source).work source = _ from MachineTapes.setWork_at _ _ _, stored]
        exact Tape.ext rfl rfl
      · exact MachineTapes.setWork_elsewhere _ chosen _
    · rfl
  have updated : WorkspaceBetween (appendAndParkTM source target) first
      ((first.rewindAt source).setWork target (registerWord word)) inputLength
      (2 * (capacity + word.length + 1) + 2) := run.1
  rw [same] at updated
  refine ⟨updated.mono (by omega), ?_⟩
  exact ⟨first.setWork_parked ready.parked (registerWord_parked _),
    ready.markers.setWork target _ (registerWord_invariant _),
    ready.fits.setWork target _ (by change 1 ≤ capacity; omega)
      (fun j farther => registerWord_blank_after j (by omega)), ready.inputHead, ready.outputBlank⟩

end RelativizedClasses
