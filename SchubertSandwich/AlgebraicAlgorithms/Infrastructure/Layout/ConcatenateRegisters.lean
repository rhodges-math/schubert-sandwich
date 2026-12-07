import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.SeekBinaryEnd
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.FixedRegisterProgram

/-! # Concatenating two parked binary work registers -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Append the source register to the target's previous word and rewind both heads. -/
def concatenateRegistersTM {n : ℕ} (source target : Fin n) : TM n :=
  seqTM (seekBinaryEndTM target) (appendAndParkTM source target)

/-- The complete concatenation has linear workspace and changes only the target. -/
theorem concatenateRegisters_between {n inputLength cap : ℕ} {source target : Fin n}
    (different : source ≠ target) (frame : MachineTapes n) (ready : RegisterFrameReady frame
      inputLength cap)
    (left right : List Bool)
    (leftStored : frame.work target = registerWord left)
    (rightStored : frame.work source = registerWord right)
    (room : (left ++ right).length + 1 ≤ cap) :
    let finish := frame.setWork target (registerWord (left ++ right))
    WorkspaceBetween (concatenateRegistersTM source target) frame finish inputLength (4 * cap + 2) ∧
      RegisterFrameReady finish inputLength cap := by
  let middle := frame.setWork target (binaryWordCursor left left.length)
  obtain ⟨seek, middleReady⟩ := seekBinaryEnd_between target frame ready left leftStored
    (by simp only [List.length_append] at room; omega)
  have saved : middle.work source = registerWord right :=
    (MachineTapes.setWork_elsewhere _ different _).trans rightStored
  have starts : (middle.work source).HasBinarySuffix right := by
    rw [saved]
    exact binaryWordCursor_suffix _ 0
  have ends : (middle.work target).HasBinaryPrefix left := by
    rw [show middle.work target = _ from MachineTapes.setWork_at _ _ _]
    exact binaryWordCursor_prefix left
  have same : (middle.rewindAt source).setWork target (registerWord (left ++ right)) =
      frame.setWork target (registerWord (left ++ right)) := by
    refine MachineTapes.ext_work rfl (fun i => ?_) rfl
    by_cases isTarget : i = target
    · subst i
      rw [MachineTapes.setWork_at, MachineTapes.setWork_at]
    · rw [MachineTapes.setWork_elsewhere _ isTarget _, MachineTapes.setWork_elsewhere _ isTarget _]
      by_cases isSource : i = source
      · subst i
        change (middle.setWork source ⟨1, (middle.work source).cells⟩).work source = _
        rw [MachineTapes.setWork_at, saved, rightStored]
        rfl
      · exact (MachineTapes.setWork_elsewhere _ isSource _).trans
          (MachineTapes.setWork_elsewhere _ isTarget _)
  have append := (appendAndPark_between different middle middleReady starts ends).1
  rw [same] at append
  refine ⟨WorkspaceBetween.seq_parked (by omega) (ready.markers.cfg _) middleReady.parked
    (seek.mono (by omega)) (append.mono (by simp only [List.length_append] at room; omega)), ?_⟩
  exact ready.setWord target _ room

end RelativizedClasses
