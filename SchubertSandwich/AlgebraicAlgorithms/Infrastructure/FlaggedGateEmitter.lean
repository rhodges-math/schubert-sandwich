import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Branch
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.EmitGatePlan
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.PairWorkRegisters
import Complexitylib.Models.TuringMachine.Tape.Encoding
import Complexitylib.Models.TuringMachine.OutputSemantics

/-! # Dispatching a gate from two parked Boolean registers -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Each tag is read once. Neither read changes the preserved arithmetic registers. -/
def registerFlagPairTM {n : ℕ} (left right : Fin n) (program : Bool → Bool → TM n) : TM n :=
  registerTagTM left 1 (fun l =>
    registerTagTM right 1 (fun r => program (l.headD false) (r.headD false)))

/-- The tag heads advance to their first blanks before the selected program runs. -/
theorem registerFlagPair_between {n inputLength cap budget : ℕ} (left right : Fin n)
    (different : left ≠ right) (program : Bool → Bool → TM n) (first finish : MachineTapes n)
      (a b : Bool)
    (ready : RegisterFrameReady first inputLength cap)
    (storedA : first.work left = registerWord [a]) (storedB : first.work right = registerWord [b])
    (enough : 2 ≤ cap) (more : cap ≤ budget) (parked : finish.Parked)
    (runs : WorkspaceBetween (program a b)
      (advanceTagFrame (advanceTagFrame first left 1) right 1) finish inputLength budget) :
    WorkspaceBetween (registerFlagPairTM left right program) first finish inputLength
      (budget + 2) := by
  let mid := advanceTagFrame first left 1
  have midReady := ready.advanceOne left a storedA enough
  have bStill : mid.work right = registerWord [b] :=
    (MachineTapes.setWork_elsewhere _ different.symm _).trans storedB
  have second := directoryBranch_between right (fun flags => program a (flags.headD false))
    mid finish b midReady bStill enough more parked runs
  exact directoryBranch_between left (fun l => registerTagTM right 1
    (fun r => program (l.headD false) (r.headD false))) first finish a ready storedA enough
    (by omega) parked second

end RelativizedClasses
