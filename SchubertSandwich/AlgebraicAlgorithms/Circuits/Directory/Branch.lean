import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.RegisterTagDispatch
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Binary.CursorFrames
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.RewindRegisters

/-! # A one-bit branch preserves the remaining directory registers -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Crossing a single branch bit preserves the workspace contract of a ready frame. -/
theorem RegisterFrameReady.advanceOne {n inputLength cap : ℕ} {first : MachineTapes n}
    (ready : RegisterFrameReady first inputLength cap) (tag : Fin n) (kind : Bool)
    (stored : first.work tag = registerWord [kind]) (enough : 2 ≤ cap) :
    RegisterFrameReady (advanceTagFrame first tag 1) inputLength cap := by
  have before := ready.parked.2.1 tag
  unfold advanceTagFrame
  exact ⟨first.setWork_parked ready.parked
      ⟨by change 1 ≤ (first.work tag).head + 1; omega, before.2⟩,
    ready.markers.setWork tag _ (ready.markers.2.1 tag),
    ready.fits.setWork tag _ (by
      change (first.work tag).head + 1 ≤ cap
      rwa [stored]) (ready.fits tag).2,
    ready.inputHead, ready.outputBlank⟩

/-- The one-bit dispatcher charges only the selected branch and one extra head position. -/
theorem directoryBranch_between {n inputLength cap budget : ℕ} (tag : Fin n)
    (branch : List Bool → TM n) (first finish : MachineTapes n) (kind : Bool)
    (ready : RegisterFrameReady first inputLength cap) (stored : first.work tag = registerWord
      [kind])
    (enough : 2 ≤ cap) (more : cap ≤ budget) (parked : finish.Parked)
    (run : WorkspaceBetween (branch [kind]) (advanceTagFrame first tag 1) finish inputLength
      budget) :
    WorkspaceBetween (registerTagTM tag 1 branch) first finish inputLength (budget + 1) := by
  have scope : (first.atState ()).WithinDecisionSpace inputLength cap :=
    first.within _ ready.fits ready.inputHead (by rw [ready.outputBlank]; rfl)
  have cursor : (first.work tag).HasBinarySuffix [kind] := by
    rw [stored]
    exact binaryWordCursor_suffix _ 0
  exact registerTag_between tag branch first finish [kind] ready.parked ready.markers
    (decisionWindow_mono scope more) (by rw [stored]; exact enough.trans more) cursor parked run

end RelativizedClasses
