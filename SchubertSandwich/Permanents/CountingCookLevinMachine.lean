import Complexitylib.Classes.P
import Complexitylib.Models.TuringMachine.Deterministic
import Complexitylib.SAT.CookLevin.Assembly

/-!
# Deterministic single-tape counting verifiers

Every polynomial-time verifier has a deterministic single-tape machine with one explicit polynomial
budget. Its padded all-false-choice trace decides the verifier and its tableau emitter is in FP.
-/

namespace Permanents

open Complexity

/-- A P verifier has a deterministic single-tape decider and the existing FP tableau emitter. -/
theorem exists_singleTape_verifier {verifier : Language} (hverifier : verifier ∈ P) :
    ∃ (machine : TM 1) (budget : Polynomial ℕ),
      machine.DecidesInTime verifier budget.eval ∧
        SAT.reductionFn machine.toNTM budget.eval ∈ FP := by
  obtain ⟨degree, hdegree⟩ := Set.mem_iUnion.mp hverifier
  obtain ⟨tapes, machine, time, hdecides, hpoly⟩ := hdegree
  obtain ⟨single, hsingle⟩ := machine.exists_singleTape_decidesInTime hdecides
  obtain ⟨budget, hbudget⟩ := (NTM.singleTapeSimTime_bigO (k := tapes) hpoly).pow_polynomial_bound
  exact ⟨single, budget, TM.DecidesInTime.mono hbudget hsingle,
    SAT.reductionFn_mem_FP single.toNTM budget⟩

/-- A deterministic verifier's padded all-false trace accepts exactly the verifier language. -/
theorem verifier_trace_accepts_iff (machine : TM 1) (budget : Polynomial ℕ)
    {verifier : Language} (hverifier : machine.DecidesInTime verifier budget.eval)
    (input : List Bool) :
    ((SAT.fcfg machine.toNTM input (fun _ => false) (budget.eval input.length)).state =
        machine.toNTM.qhalt ∧
      (SAT.fcfg machine.toNTM input (fun _ => false) (budget.eval input.length)).output.cells 1 =
        Γ.one) ↔ input ∈ verifier := by
  obtain ⟨final, elapsed, htime, hreach, hhalt, hyes, hno⟩ := hverifier input
  have htrace : SAT.fcfg machine.toNTM input (fun _ => false) (budget.eval input.length) =
      final := machine.toNTM_trace_of_reachesIn hreach hhalt htime (fun _ => false)
  rw [htrace]
  constructor
  · rintro ⟨_, houtput⟩
    by_contra hnot
    exact Γ.noConfusion (houtput.symm.trans (hno hnot))
  · intro hinput
    exact ⟨hhalt, hyes hinput⟩

end Permanents
