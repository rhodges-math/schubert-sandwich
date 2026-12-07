import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.MachineTapeBoundaries
import Complexitylib.Models.TuringMachine.Subroutines.PairEmit
import Complexitylib.Models.TuringMachine.Combinators.Internal.RetargetWindow

/-! # Pairing two parked registers without using the read-only input tape -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- A parked tape storing a binary word. -/
def registerWord (word : List Bool) : Tape :=
  (Tape.init (word.map Γ.ofBool)).move .right

/-- A register word has its start marker at cell zero. -/
theorem registerWord_invariant (word : List Bool) : (registerWord word).StartInvariant :=
  (startInvariant_initOfBool word).move .right

/-- A register word has its head at cell one. -/
theorem registerWord_parked (word : List Bool) : Parked (registerWord word) :=
  ⟨le_rfl, (registerWord_invariant word).2⟩

/-- The cells of a register word represent its bit string. -/
theorem registerWord_output (word : List Bool) : (registerWord word).HasOutput word := by
  refine ⟨fun i h => ?_, ?_⟩
  · exact Tape.init_ofBool_cells_lt word i h
  · exact Tape.init_ofBool_cells_ge word word.length le_rfl

private def emitPairFromWork : TM 1 := pairInputWorkTM 0

/-- Place the second source and destination on scratch work tapes of a pairing routine. -/
def pairTwoWorkTM : TM 3 := emitPairFromWork.retargetInput.retargetOutput

private def localPairEntry (first second : List Bool) : Cfg 1 emitPairFromWork.Q :=
  ⟨emitPairFromWork.qstart, registerWord second, fun _ => registerWord first, parkedBlank⟩

/-- The two source words occupy tapes zero and one, and the paired value goes to tape two. -/
def pairTwoWorkEntry (input : Tape) (first second : List Bool) : Cfg 3 pairTwoWorkTM.Q :=
  emitPairFromWork.retargetInput.retargetCfg
    (emitPairFromWork.retargetWrap input (localPairEntry first second))

/-- A pair can be built in linear time on already parked short work words. -/
theorem pairTwoWork_run (input : Tape) (parked : Parked input) (first second : List Bool) :
    ∃ finish, pairTwoWorkTM.reachesIn (pairInputWorkTime first second)
        (pairTwoWorkEntry input first second) finish ∧
      pairTwoWorkTM.halted finish ∧ finish.input = input ∧ finish.output = parkedBlank ∧
      (finish.work 0).cells = (registerWord first).cells ∧
      (finish.work 1).cells = (registerWord second).cells ∧
      (finish.work 2).HasBinaryPrefix (pair first second) := by
  obtain ⟨finish, run, halt, _, inCells, _, workCells, _, _, output⟩ :=
    pairInputWorkTM_reachesIn (n := 1) 0 first second
      (work := fun _ => registerWord first) (inp := registerWord second) (out := parkedBlank)
      rfl rfl (registerWord_output first)
      (fun _ => ⟨registerWord_invariant first, by rfl⟩) rfl
  change emitPairFromWork.reachesIn _ (localPairEntry first second) finish at run
  obtain ⟨finalInput, movedInput⟩ := emitPairFromWork.retargetInput_reachesIn_of_reachesIn run
    (registerWord_invariant second) (fun _ => registerWord_invariant first)
    (startInvariant_initNil.move .right) input
  let intermediate := emitPairFromWork.retargetWrap finalInput finish
  let finalCfg := emitPairFromWork.retargetInput.retargetCfg intermediate
  have movedOutput := emitPairFromWork.retargetInput.retargetOutput_reachesIn_retargetCfg_frame
    movedInput
  have preserved : finalInput = input := by
    exact reachesIn_input_eq_of_idlesInput (by intro _ _ _ _; rfl) movedInput parked
  refine ⟨finalCfg, movedOutput, halt, preserved, rfl, ?_, ?_, ?_⟩
  · change (finish.work 0).cells = _
    exact workCells
  · change finish.input.cells = _
    exact inCells
  · change finish.output.HasBinaryPrefix _
    exact output

end RelativizedClasses
