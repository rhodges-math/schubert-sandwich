import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.RegisterTagDispatch
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.ParkedRegisterAppend
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Binary.CursorFrames
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.FixedRegisterProgram

/-! # Append a source word to a one-bit prefix on its destination tape -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Consume the one-bit prefix as a tag whose two branches append the same source. -/
def prependRegisterBitTM {n : ℕ} (source target : Fin n) : TM n :=
  registerTagTM target 1 (fun _ => appendAndParkTM source target)

/-- A prepared prefix bit and an arbitrary data word are joined in linear workspace. -/
theorem prependRegisterBit_between {n inputLength cap : ℕ} (source target : Fin n)
    (different : source ≠ target) (first : MachineTapes n)
    (ready : RegisterFrameReady first inputLength cap) (bit : Bool) (word : List Bool)
    (stored : first.work source = registerWord word)
    (bitReady : first.work target = registerWord [bit])
    (fit : word.length + 3 ≤ cap) :
    let finish := first.setWork target (registerWord (bit :: word))
    WorkspaceBetween (prependRegisterBitTM source target) first finish inputLength (4 * cap + 3) ∧
      RegisterFrameReady finish inputLength cap := by
  let middle := advanceTagFrame first target 1
  let finish := first.setWork target (registerWord (bit :: word))
  have targetCell : middle.work target = binaryWordCursor [bit] 1 := by
    rw [show middle.work target = _ from MachineTapes.setWork_at _ _ _, bitReady]
    rfl
  have other (i : Fin n) (neq : i ≠ target) : middle.work i = first.work i :=
    MachineTapes.setWork_elsewhere _ neq _
  have midReady : RegisterFrameReady middle inputLength cap := by
    refine ⟨first.setWork_parked ready.parked ?_,
      ready.markers.setWork target _ (ready.markers.2.1 target),
      ready.fits.setWork target _ ?_ (ready.fits target).2, ready.inputHead, ready.outputBlank⟩
    · refine ⟨?_, (ready.parked.2.1 target).2⟩
      change 1 ≤ (first.work target).head + 1
      omega
    · change (first.work target).head + 1 ≤ cap
      rw [bitReady]
      change 1 + 1 ≤ cap
      omega
  have readWord : (middle.work source).HasBinarySuffix word := by
    rw [other source different, stored]
    exact binaryWordCursor_suffix word 0
  have prewritten : (middle.work target).HasBinaryPrefix [bit] := by
    rw [targetCell]
    exact binaryWordCursor_prefix [bit]
  have rest := appendAndPark_between different middle midReady readWord prewritten
  have stable : (middle.rewindAt source).setWork target (registerWord ([bit] ++ word))
    = finish := by
    refine MachineTapes.ext_work ?_ ?_ ?_
    · rfl
    · intro i
      by_cases atTarget : i = target
      · subst i
        rw [show ((middle.rewindAt source).setWork target (registerWord ([bit] ++ word))).work
          target = _ from MachineTapes.setWork_at _ _ _, show finish.work target = _
            from MachineTapes.setWork_at _ _ _]
        rfl
      · rw [MachineTapes.setWork_elsewhere _ atTarget _,
          show finish.work i = first.work i from MachineTapes.setWork_elsewhere _ atTarget _]
        by_cases atSource : i = source
        · subst i
          rw [show (middle.rewindAt source).work source = _ from MachineTapes.setWork_at _ _ _,
            other source different, stored]
          exact Tape.ext rfl rfl
        · rw [show (middle.rewindAt source).work i = middle.work i from
            MachineTapes.setWork_elsewhere _ atSource _, other i atTarget]
    · rfl
  have branch : WorkspaceBetween (appendAndParkTM source target) middle finish inputLength
    (4 * cap + 2) := by
    rw [← stable]
    exact rest.1.mono (by omega)
  have settled := ready.setWord target (bit :: word) (by simp only [List.length_cons]; omega)
  have inWindow : (first.atState ()).WithinDecisionSpace inputLength cap :=
    first.within _ ready.fits ready.inputHead (by rw [ready.outputBlank]; rfl)
  have tagHere : (first.work target).HasBinarySuffix [bit] := by
    rw [bitReady]
    exact binaryWordCursor_suffix [bit] 0
  have run := registerTag_between target (fun _ => appendAndParkTM source target)
    first finish [bit] ready.parked ready.markers
    (decisionWindow_mono inWindow (by omega : cap ≤ 4 * cap + 2)) (by
      rw [bitReady]
      change 1 + 1 ≤ 4 * cap + 2
      omega) tagHere settled.parked branch
  exact ⟨run, settled⟩

end RelativizedClasses
