import SchubertSandwich.RelativizedClasses.IndexedParallel
import Complexitylib.Classes.P.Cobham.Internal.FstBlock
import Complexitylib.Models.TuringMachine.Subroutines.Counter
import Complexitylib.Models.TuringMachine.Tape.Encoding
import Complexitylib.Models.TuringMachine.Frame

/-! # Reading the compact header of a long paired input -/

namespace RelativizedClasses

open Complexity Complexity.Cobham

private def headerCfg (state : ScanPhase) (input output : Tape) : Cfg 0 fstBlockTM.Q :=
  ⟨state, input, fun i => Fin.elim0 i, output⟩

private theorem tape_move_stay (tape : Tape) : tape.move .stay = tape := rfl

private theorem blankOutput_idle {output : Tape} {header : List Bool}
    (headerSeen : output.HasBinaryPrefix header) :
    output.writeAndMove Γ.blank .stay = output := by
  have notStart : output.read ≠ Γ.start := by rw [headerSeen.read_blank]; decide
  simpa [headerSeen.read_blank, TM.readBackWrite, TM.idleDir, Γw.toΓ] using
    Tape.writeAndMove_readBack_idle_of_ne_start output notStart

private theorem scanHeader_exact (header suffix accumulated : List Bool)
    (input output : Tape) (remaining : input.HasBinarySuffix (pair header suffix))
    (written : output.HasBinaryPrefix accumulated) :
    ∃ finish, fstBlockTM.reachesIn (2 * header.length + 2)
        (headerCfg .scanA input output) finish ∧
      fstBlockTM.halted finish ∧ finish.output.HasBinaryPrefix (accumulated ++ header) := by
  induction header generalizing accumulated input output with
  | nil =>
    have start : input.HasBinarySuffix (false :: true :: suffix) := remaining
    have firstRead : input.read = Γ.zero := start.read_cons
    have lastRead : (input.move .right).read = Γ.one := start.move_right_cons.read_cons
    have first : fstBlockTM.step (headerCfg .scanA input output) =
        some (headerCfg .scanBfalse (input.move .right) output) := by
      simp [TM.step, fstBlockTM, headerCfg, firstRead, written.read_blank,
        TM.readBackWrite, TM.idleDir, blankOutput_idle written]
      funext i
      exact i.elim0
    have second : fstBlockTM.step (headerCfg .scanBfalse (input.move .right) output) =
        some (headerCfg .done (input.move .right) output) := by
      simp [TM.step, fstBlockTM, headerCfg, lastRead, written.read_blank, TM.readBackWrite,
        TM.idleDir, tape_move_stay, blankOutput_idle written]
      funext i
      exact i.elim0
    refine ⟨headerCfg .done (input.move .right) output, .step first (.step second .zero),
      rfl, ?_⟩
    simpa only [headerCfg, List.append_nil] using written
  | cons bit tail ih =>
    rw [pair_cons_eq] at remaining
    have firstRead : input.read = Γ.ofBool bit := remaining.read_cons
    have secondRead : (input.move .right).read = Γ.ofBool bit :=
      remaining.move_right_cons.read_cons
    let scanned := (input.move .right).move .right
    let nextOut := output.writeAndMove (Γ.ofBool bit) .right
    let scanSecond := if bit then ScanPhase.scanBtrue else ScanPhase.scanBfalse
    have first : fstBlockTM.step (headerCfg .scanA input output) =
        some (headerCfg scanSecond (input.move .right) output) := by
      cases bit <;> simp [TM.step, fstBlockTM, headerCfg, scanSecond, firstRead, Γ.ofBool,
        written.read_blank, TM.readBackWrite, TM.idleDir, blankOutput_idle written]
      all_goals
        funext i
        exact i.elim0
    have second : fstBlockTM.step (headerCfg scanSecond (input.move .right) output) =
        some (headerCfg .scanA scanned nextOut) := by
      cases bit <;> simp [TM.step, fstBlockTM, headerCfg, scanSecond, secondRead, Γ.ofBool,
        Γw.ofBool, scanned, nextOut]
      all_goals
        funext i
        exact i.elim0
    have nextWritten : nextOut.HasBinaryPrefix (accumulated ++ [bit]) :=
      Tape.hasBinaryPrefix_write_bit bit written
    obtain ⟨finish, rest, halt, result⟩ :=
      ih (accumulated ++ [bit]) scanned nextOut remaining.move_right_cons.move_right_cons
        nextWritten
    have timed := TM.reachesIn.step first (TM.reachesIn.step second rest)
    rw [show 2 * tail.length + 2 + 1 + 1 = 2 * (bit :: tail).length + 2 by
      simp only [List.length_cons]; omega] at timed
    exact ⟨finish, timed, halt, by
      simpa only [List.singleton_append, List.append_assoc] using result⟩

/-- The header transcriber with its input and output already parked on cell one. -/
def parkedHeaderTM : TM 0 := { fstBlockTM with qstart := .scanA }

private theorem parkedHeaderTM_same_step (c : Cfg 0 fstBlockTM.Q) :
    parkedHeaderTM.step c = fstBlockTM.step c := rfl

/-- The parked parser may run alongside arbitrary parked tapes, without copying the read-only
tail. -/
theorem parkedHeaderTM_pair_run (header tail : List Bool) :
    ∃ finish, parkedHeaderTM.reachesIn (2 * header.length + 2)
        ⟨parkedHeaderTM.qstart, (Tape.init ((pair header tail).map Γ.ofBool)).move .right,
          fun i => Fin.elim0 i, TM.parkedBlank⟩ finish ∧
      parkedHeaderTM.halted finish ∧ finish.output.HasBinaryPrefix header := by
  obtain ⟨finish, trace, halt, written⟩ := scanHeader_exact header tail [] _ _
    (Tape.init_move_right_hasBinarySuffix (pair header tail))
    Tape.init_nil_move_right_hasBinaryPrefix_nil
  have mapped := TM.reachesIn_map (tm := fstBlockTM) (tm' := parkedHeaderTM) (fun c => c)
    (fun before _ step => (parkedHeaderTM_same_step before).trans step) trace
  exact ⟨finish, mapped, halt, by simpa only [List.nil_append] using written⟩

end RelativizedClasses
