import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RequestParser
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.PreparedReadoutDecision
import Complexitylib.Models.TuringMachine.Subroutines.ParkRewind
import Mathlib.Tactic.FinCases
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RunRegisterBounds

/-! # Park the four decoded directory fields -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Parse the four fields and return the original read-only tape to its first digit. -/
def directoryParsedFieldsTM : TM 4 :=
  seqTM directoryParseTM (parkRewindTM [0, 1, 2, 3])

/-- The parser and rewinds use workspace linear in the original directory request. -/
theorem directoryParsedFields_between (shape : List Bool) (query : Option (List Bool × List Bool)) :
    let packet := pair shape (directoryQueryWord query)
    let first := parkedMachineTapes 4 packet
    let last : MachineTapes 4 :=
      ⟨registerWord packet, fun i => registerWord (directoryFields shape query i), parkedBlank⟩
    WorkspaceBetween directoryParsedFieldsTM first last packet.length (32 * (packet.length + 1)) ∧
      RegisterFrameReady last packet.length (32 * (packet.length + 1)) := by
  let packet := pair shape (directoryQueryWord query)
  let first := parkedMachineTapes 4 packet
  let last : MachineTapes 4 :=
    ⟨registerWord packet, fun i => registerWord (directoryFields shape query i), parkedBlank⟩
  let bound := packet.length + 2
  let rewind : TM 4 := parkRewindTM [0, 1, 2, 3]
  obtain ⟨duration, finish, elapsed, trace, parked, output, fields⟩ :=
    directoryParse_trace shape query
  change duration ≤ packet.length + 1 at elapsed
  have firstMarker : first.Markers :=
    ⟨registerWord_invariant _, fun _ => startInvariant_initNil.move .right,
      startInvariant_initNil.move .right⟩
  have firstFit : (first.atState directoryParseTM.qstart).WithinDecisionSpace packet.length 1 := by
    refine ⟨⟨fun _ => le_rfl, ?_⟩, ?_⟩
    · change 1 ≤ packet.length + 1 + 1
      omega
    · change 1 ≤ 2
      decide
  have parse : WorkspaceBetween directoryParseTM first finish packet.length bound := by
    have trace' : directoryParseTM.reachesIn duration (first.atState directoryParseTM.qstart)
        (finish.atState directoryParseTM.qhalt) := trace
    exact (WorkspaceBetween.of_timed firstFit trace').mono (by unfold bound; omega)
  have markers := parse.markers firstMarker
  have fit : (finish.atState rewind.qstart).WithinDecisionSpace packet.length bound :=
    parse.1 _ (TM.reaches_of_reachesIn trace)
  have exactHeads := head_le_start_add_of_reachesIn directoryParseTM trace
  have inputHead : finish.input.head ≤ bound := by
    have hi := exactHeads.1
    change finish.input.head ≤ 1 + duration at hi
    unfold bound
    omega
  have rewindRun := parkRewindTM_hoareTime ([0, 1, 2, 3] : List (Fin 4))
    (by decide) bound (by unfold bound; omega) finish.input finish.work finish.output
    markers.1 markers.2.1 markers.2.2 inputHead (fun i _ => fit.1.1 i)
  obtain ⟨final, time, clocked, run, halted, input, work, finalOutput⟩ :=
    rewindRun finish.input finish.work finish.output ⟨rfl, rfl, rfl⟩
  have inputCells : finish.input.cells = (registerWord packet).cells :=
    input_cells_eq_of_reachesIn trace
  have finalEq : final = last.atState rewind.qhalt := by
    refine Cfg.ext halted ?_ ?_ ?_
    · exact input.trans (Tape.ext rfl inputCells)
    · funext i
      rw [work]
      have chosen : i ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases i <;> decide
      simp only [ite_eq_left chosen]
      exact Tape.ext rfl ((fields i).cells_eq_init (markers.2.1 i).1)
    · exact finalOutput.trans (by rw [output]; rfl)
  have live : 1 ≤ packet.length := by simp [packet]; omega
  have total : bound + time ≤ 32 * (packet.length + 1) := by
    change time ≤ 1 + 1 + (2 * (max (bound + 2) (4 * (bound + 3) + 1) + 1) + 1) at clocked
    rw [max_eq_right (by omega : bound + 2 ≤ 4 * (bound + 3) + 1)] at clocked
    unfold bound at *
    omega
  have finishRewind : WorkspaceBetween rewind finish last packet.length
        (32 * (packet.length + 1)) :=
    (WorkspaceBetween.of_timed fit (finalEq ▸ run)).mono total
  have whole := (parse.mono (by unfold bound; omega :
    bound ≤ 32 * (packet.length + 1))).seq_parked
    (by omega) (firstMarker.cfg _) parked finishRewind
  refine ⟨whole, ?_⟩
  refine ⟨⟨registerWord_parked _, fun _ => registerWord_parked _, parked_parkedBlank⟩,
    ⟨registerWord_invariant _, fun _ => registerWord_invariant _, startInvariant_initNil.move
      .right⟩,
    fun i => ⟨by change 1 ≤ _; omega, fun j beyond => registerWord_blank_after j ?_⟩,
    by change 1 ≤ _; omega, rfl⟩
  change 32 * (packet.length + 1) < j at beyond
  have fieldSize : (directoryFields shape query i).length ≤ packet.length := by
    cases query with
    | none =>
      fin_cases i <;> simp [directoryFields, packet, directoryQueryWord]
      omega
    | some data =>
      obtain ⟨layer, wire⟩ := data
      fin_cases i <;> simp [directoryFields, packet, directoryQueryWord]
      all_goals omega
  exact fieldSize.trans_lt (by omega)

end RelativizedClasses
