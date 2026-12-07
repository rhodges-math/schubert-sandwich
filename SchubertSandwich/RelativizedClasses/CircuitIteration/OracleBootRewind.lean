import SchubertSandwich.RelativizedClasses.CircuitIteration.OracleBootLayout
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RewindInputBoundary

/-! # Park the input and copied registers after each bounded startup scan -/

namespace RelativizedClasses.CircuitIteration

open Complexity Complexity.TM

/-- The two rewinds preserve all the data and make both registers ready for the next stage. -/
theorem rewindCopiedInput_run {n : ℕ} (dst : Fin n) (before : MachineTapes n)
    (raw word : List Bool) (peak : ℕ) (pos : 1 ≤ peak) (parked : before.Parked)
    (markers : before.Markers) (fit : before.RegistersFit peak)
    (inputBound : before.input.head ≤ raw.length + 1) (output : before.output = parkedBlank)
    (input : before.input.cells = (registerWord raw).cells)
    (written : (before.work dst).cells = (registerWord word).cells) :
    let next := { before.setWork dst (registerWord word) with input := registerWord raw }
    WorkspaceBetween (seqTM rewindInputTM (rewindWorkTM dst)) before next raw.length
      (2 * peak + 2) ∧ next.Parked ∧ next.Markers ∧ next.RegistersFit peak := by
  intro next
  let middle : MachineTapes n := { before with input := registerWord raw }
  have middleEq : ({ before with input := ⟨1, before.input.cells⟩ } : MachineTapes n) = middle :=
    MachineTapes.ext_work (Tape.ext rfl input) (fun _ => rfl) rfl
  have h := rewindInputTM_between before raw.length peak pos markers parked
    (MachineTapes.within _ fit inputBound (by rw [output]; rfl))
  rw [middleEq] at h
  have parkMiddle : middle.Parked := ⟨registerWord_parked _, parked.2⟩
  have markMiddle : middle.Markers := ⟨registerWord_invariant _, markers.2⟩
  have endEq : middle.rewindAt dst = next := by
    refine MachineTapes.ext_work rfl ?_ rfl
    intro i
    by_cases same : i = dst
    · subst i
      exact (middle.rewindAt_eq_registerWord written).trans (MachineTapes.setWork_at _ _ _).symm
    · exact (MachineTapes.setWork_elsewhere middle same _).trans
        (MachineTapes.setWork_elsewhere before same _).symm
  have g := rewindWorkTM_between dst middle raw.length peak parkMiddle (markMiddle.2.1 dst)
    (MachineTapes.within _ fit (by change 1 ≤ _; omega) (by
      change before.output.head = 1
      rw [output]
      rfl))
  change WorkspaceBetween (rewindWorkTM dst) middle (middle.rewindAt dst)
    raw.length (peak + (peak + 2)) at g
  rw [show peak + (peak + 2) = 2 * peak + 2 by omega, endEq] at g
  refine ⟨(h.mono (by omega)).seq_parked (by omega) (markers.cfg _) parkMiddle g, ?_, ?_, ?_⟩
  · exact endEq ▸ parkMiddle.rewindAt dst
  · exact endEq ▸ markMiddle.rewindAt dst
  · exact endEq ▸ MachineTapes.RegistersFit.rewindAt (tapes := middle) fit dst pos

end RelativizedClasses.CircuitIteration
